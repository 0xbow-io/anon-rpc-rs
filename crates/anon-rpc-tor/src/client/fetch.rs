use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::net::SocketAddr;

use super::circ::{CircId, Launch, Purpose, circuit_params};
use super::netdir::{HopKind, HopSpec};
use super::span::{Component, Scope};
use super::{Client, Transport, Work};
use crate::congestion::flow::StreamFlow;
use crate::dirclient::{self, Encoding};
use crate::kind::Kind;
use crate::path::manager::{GuardStatus, RequestId as GuardRequest};
use crate::path::relay::RelayIds;
use crate::relay::RelayCommand;
use crate::stream::Kind as StreamKind;

pub(crate) const FETCHES_MAX: usize = 32;
pub(crate) const DIR_REQUEST_TIMEOUT_MS: u64 = 60_000;
pub(crate) const RESPONSE_LEN_MAX: usize = crate::dir::CONSENSUS_LEN_MAX;
pub const DECODED_LEN_MAX: usize = 32 << 20;
pub(crate) const DEFLATE_MEMBERS_MAX: u32 = 64;
pub(crate) const ZSTD_ATTEMPTS_MAX: u32 = 4;
pub(crate) const ZSTD_WINDOW_MAX: u64 = 8 << 20;
pub(crate) const ZSTD_RATIO_GUESS: usize = 8;
pub(crate) const ZSTD_FRAMES_MAX: u32 = 64;
const ZSTD_SKIPPABLE_MAGIC: u32 = 0x184D_2A50;
const ZSTD_SKIPPABLE_MAGIC_MASK: u32 = 0xFFFF_FFF0;
const ZSTD_SKIPPABLE_HEADER_LEN: usize = 8;

const _: () = assert!(
    crate::dir::CONSENSUS_LEN_MAX <= DECODED_LEN_MAX
        && DECODED_LEN_MAX <= crate::dir::DOCUMENTS_LEN_MAX
);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Doc {
    Consensus,
    Certs(Vec<([u8; 20], [u8; 20])>),
    CurrentCerts(Vec<[u8; 20]>),
    Microdescs(Vec<[u8; 32]>),
    OnionDescriptor([u8; 32], u32),
}

impl Doc {
    pub(crate) fn name(&self) -> &'static str {
        match self {
            Self::Consensus => "fetch-consensus",
            Self::Certs(_) => "fetch-authority-certs",
            Self::CurrentCerts(_) => "prefetch-authority-certs",
            Self::Microdescs(_) => "fetch-microdescs",
            Self::OnionDescriptor(..) => "fetch-onion-descriptor",
        }
    }

    pub(crate) fn anonymized(&self) -> bool {
        matches!(self, Self::OnionDescriptor(..))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Source {
    pub(crate) ids: RelayIds,
    pub(crate) address: SocketAddr,
    pub(crate) guard: Option<GuardRequest>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct FetchId(u32);

pub(crate) struct AwaitCircuit {
    started_ms: u64,
}

pub(crate) struct AwaitConnected {
    stream_id: u16,
    started_ms: u64,
    requested: bool,
}

const PLACEHOLDER: FetchPhase = FetchPhase::AwaitCircuit(AwaitCircuit { started_ms: 0 });

pub(crate) struct Reading {
    stream_id: u16,
    started_ms: u64,
}

pub(crate) enum FetchPhase {
    AwaitCircuit(AwaitCircuit),
    AwaitConnected(AwaitConnected),
    Reading(Reading),
}

impl AwaitCircuit {
    fn begun(self, stream_id: u16, now_ms: u64, requested: bool) -> (AwaitConnected, u64) {
        let next = AwaitConnected {
            stream_id,
            started_ms: self.started_ms,
            requested,
        };
        (next, now_ms.saturating_sub(self.started_ms))
    }
}

impl AwaitConnected {
    fn connected(self) -> Reading {
        Reading {
            stream_id: self.stream_id,
            started_ms: self.started_ms,
        }
    }
}

impl FetchPhase {
    fn stream_id(&self) -> Option<u16> {
        match self {
            Self::AwaitCircuit(_) => None,
            Self::AwaitConnected(phase) => Some(phase.stream_id),
            Self::Reading(phase) => Some(phase.stream_id),
        }
    }
}

pub(crate) struct Fetch {
    pub(crate) doc: Doc,
    pub(crate) source: Source,
    circ: CircId,
    hop: usize,
    phase: FetchPhase,
    deadline_ms: u64,
    body: Vec<u8>,
    flow: Option<StreamFlow>,
}

pub(crate) struct Fetches {
    map: BTreeMap<FetchId, Fetch>,
    next_id: u32,
}

impl Fetches {
    pub(crate) fn new() -> Self {
        Self {
            map: BTreeMap::new(),
            next_id: 1,
        }
    }

    pub(crate) fn next_deadline_ms(&self) -> Option<u64> {
        self.map.values().map(|fetch| fetch.deadline_ms).min()
    }

    fn find(&self, circ: CircId, stream_id: u16) -> Option<FetchId> {
        self.map
            .iter()
            .find(|(_, fetch)| fetch.circ == circ && fetch.phase.stream_id() == Some(stream_id))
            .map(|(id, _)| *id)
    }

    pub(crate) fn owns(&self, circ: CircId, stream_id: u16) -> bool {
        self.find(circ, stream_id).is_some()
    }

    pub(crate) fn uses(&self, circ: CircId) -> bool {
        self.map.values().any(|fetch| fetch.circ == circ)
    }

    pub(crate) fn has_doc(&self, doc: &Doc) -> bool {
        self.map.values().any(|fetch| fetch.doc == *doc)
    }

    pub(crate) fn has_boot_docs(&self) -> bool {
        self.map
            .values()
            .any(|fetch| !matches!(fetch.doc, Doc::OnionDescriptor(..)))
    }

    pub(crate) fn has_certs(&self) -> bool {
        self.map
            .values()
            .any(|fetch| matches!(fetch.doc, Doc::Certs(_)))
    }

    fn reading_doc(&self, doc: &Doc, except: FetchId) -> bool {
        self.map.iter().any(|(id, fetch)| {
            *id != except && fetch.doc == *doc && matches!(fetch.phase, FetchPhase::Reading(_))
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FetchError {
    Timeout,
    Circuit(Kind),
    Ended(u8),
    TooLarge,
    Head(dirclient::HeadError),
    Status(u16),
    Encoding,
    Decode,
}

impl FetchError {
    pub(crate) fn kind(self) -> Kind {
        match self {
            Self::Timeout => Kind::TorNetworkTimeout,
            Self::Circuit(kind) => kind,
            Self::Ended(_)
            | Self::TooLarge
            | Self::Head(_)
            | Self::Status(_)
            | Self::Encoding
            | Self::Decode => Kind::TorDirectoryError,
        }
    }
}

fn md_path(digests: &[[u8; 32]]) -> String {
    let mut path = String::from("/tor/micro/d/");
    for (index, digest) in digests.iter().enumerate() {
        if index > 0 {
            path.push('-');
        }
        path.push_str(&ct_base64::encode(
            digest,
            ct_base64::Alphabet::StandardUnpadded,
        ));
    }
    path
}

fn hex(bytes: &[u8], out: &mut String) {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    for byte in bytes {
        for nibble in [byte >> 4, byte & 0x0f] {
            out.push(char::from(
                DIGITS.get(usize::from(nibble)).copied().unwrap_or(b'0'),
            ));
        }
    }
}

fn certs_path(pairs: &[([u8; 20], [u8; 20])]) -> String {
    let mut path = String::from("/tor/keys/fp-sk/");
    for (index, (identity, signing)) in pairs.iter().enumerate() {
        if index > 0 {
            path.push('+');
        }
        hex(identity, &mut path);
        path.push('-');
        hex(signing, &mut path);
    }
    path
}

fn current_certs_path(identities: &[[u8; 20]]) -> String {
    let mut path = String::from("/tor/keys/fp/");
    for (index, identity) in identities.iter().enumerate() {
        if index > 0 {
            path.push('+');
        }
        hex(identity, &mut path);
    }
    path
}

pub(crate) fn request_path(doc: &Doc) -> String {
    match doc {
        Doc::Consensus => String::from("/tor/status-vote/current/consensus-microdesc"),
        Doc::Certs(pairs) => certs_path(pairs),
        Doc::CurrentCerts(identities) => current_certs_path(identities),
        Doc::Microdescs(digests) => md_path(digests),
        Doc::OnionDescriptor(blinded, _) => crate::onion::desc::fetch_path(blinded),
    }
}

fn inflate(body: &[u8]) -> Result<Vec<u8>, FetchError> {
    let mut out = Vec::new();
    if body.is_empty() {
        return Ok(out);
    }
    let mut rest = body;
    for _ in 0..DEFLATE_MEMBERS_MAX {
        let room = DECODED_LEN_MAX.saturating_sub(out.len());
        let (bytes, after) =
            inflate_decoder::decompress(inflate_decoder::Wrapper::Zlib, rest, room)
                .map_err(|_| FetchError::Decode)?;
        if out.is_empty() {
            out = bytes;
        } else {
            out.extend_from_slice(&bytes);
        }
        rest = after;
        if rest.is_empty() {
            return Ok(out);
        }
    }
    Err(FetchError::Decode)
}

fn skip_zstd_skippable(frame: &[u8]) -> Result<Option<&[u8]>, FetchError> {
    let Some((magic, rest)) = frame.split_first_chunk::<4>() else {
        return Ok(None);
    };
    if u32::from_le_bytes(*magic) & ZSTD_SKIPPABLE_MAGIC_MASK != ZSTD_SKIPPABLE_MAGIC {
        return Ok(None);
    }
    let (size, rest) = rest.split_first_chunk::<4>().ok_or(FetchError::Decode)?;
    let size = usize::try_from(u32::from_le_bytes(*size)).map_err(|_| FetchError::Decode)?;
    assert!(frame.len() >= ZSTD_SKIPPABLE_HEADER_LEN);
    rest.get(size..).map(Some).ok_or(FetchError::Decode)
}

fn unzstd_frame<'f>(
    decoder: &mut zstd_decoder::Decoder,
    frame: &'f [u8],
    room: usize,
) -> Result<(Vec<u8>, &'f [u8]), FetchError> {
    let mut len = frame.len().saturating_mul(ZSTD_RATIO_GUESS).min(room);
    for _ in 0..ZSTD_ATTEMPTS_MAX {
        match decoder.decode_up_to(frame, len, ZSTD_WINDOW_MAX) {
            Ok(answer) => return Ok(answer),
            Err(zstd_decoder::Error::Longer { at_least }) if len < room => {
                let wanted = usize::try_from(at_least).unwrap_or(usize::MAX);
                len = wanted.max(len.saturating_mul(2)).min(room);
            }
            Err(_) => return Err(FetchError::Decode),
        }
    }
    Err(FetchError::Decode)
}

fn unzstd(body: &[u8]) -> Result<Vec<u8>, FetchError> {
    let mut decoder = zstd_decoder::Decoder::new();
    let mut out = Vec::new();
    let mut rest = body;
    for _ in 0..ZSTD_FRAMES_MAX {
        rest = if let Some(after) = skip_zstd_skippable(rest)? {
            after
        } else {
            let room = DECODED_LEN_MAX - out.len();
            let (bytes, after) = unzstd_frame(&mut decoder, rest, room)?;
            if out.is_empty() {
                out = bytes;
            } else {
                out.extend_from_slice(&bytes);
            }
            after
        };
        assert!(out.len() <= DECODED_LEN_MAX);
        if rest.is_empty() {
            return Ok(out);
        }
    }
    Err(FetchError::Decode)
}

pub fn decode_dir_response(response: &[u8]) -> Result<Vec<u8>, Kind> {
    decode_response(response, false).map_err(FetchError::kind)
}

pub(crate) fn decode_response(response: &[u8], anonymized: bool) -> Result<Vec<u8>, FetchError> {
    let (head, used) = dirclient::read_head(response)
        .map_err(FetchError::Head)?
        .ok_or(FetchError::Head(dirclient::HeadError::NewLine))?;
    if head.status != 200 {
        return Err(FetchError::Status(head.status));
    }
    let body = response.get(used..).unwrap_or_default();
    match head.encoding(anonymized).ok_or(FetchError::Encoding)? {
        Encoding::Identity => Ok(body.to_vec()),
        Encoding::Deflate => inflate(body),
        Encoding::Zstd => unzstd(body),
    }
}

impl<T: Transport> Client<T> {
    fn fetch_scope(&self, doc: &Doc) -> Scope {
        match doc {
            Doc::OnionDescriptor(_, connect) => self.onion_scope(*connect),
            _ => Scope::Client,
        }
    }

    fn fetch_scope_of(&self, id: FetchId) -> Scope {
        self.fetches
            .map
            .get(&id)
            .map_or(Scope::Unattributed, |fetch| self.fetch_scope(&fetch.doc))
    }

    pub(crate) fn start_fetch(&mut self, doc: Doc, source: Source) -> Result<(), Kind> {
        if self.fetches.map.len() >= FETCHES_MAX {
            return Err(Kind::TransientFailure);
        }
        let circ = match self.dir_circuit(source.ids) {
            Some(circ) => {
                if let Some(request) = source.guard {
                    let now = self.now;
                    let reported = self.guards.report(
                        &mut self.rng,
                        request,
                        GuardStatus::AttemptAbandoned,
                        now,
                    );
                    self.note_guard_report(reported);
                }
                circ
            }
            None => self.launch(Launch {
                purpose: Purpose::Dir,
                hops: alloc::vec![HopSpec {
                    ids: source.ids,
                    address: source.address,
                    kind: HopKind::Fast,
                    message: Vec::new(),
                    flow_control: false,
                    cgo: false,
                    verbatim: Vec::new(),
                }],
                guard: source.guard,
                params: circuit_params(&[], false),
                isolation: None,
                exit_ports: Vec::new(),
            })?,
        };
        self.start_fetch_on(doc, source, circ, 0)
    }

    pub(crate) fn start_fetch_on(
        &mut self,
        doc: Doc,
        source: Source,
        circ: CircId,
        hop: usize,
    ) -> Result<(), Kind> {
        if self.fetches.map.len() >= FETCHES_MAX {
            return Err(Kind::TransientFailure);
        }
        let id = FetchId(self.fetches.next_id);
        self.fetches.next_id = self.fetches.next_id.wrapping_add(1).max(1);
        let fetch = Fetch {
            doc,
            source,
            circ,
            hop,
            phase: FetchPhase::AwaitCircuit(AwaitCircuit {
                started_ms: self.now.mono_ms,
            }),
            deadline_ms: self.now.mono_ms.saturating_add(DIR_REQUEST_TIMEOUT_MS),
            body: Vec::new(),
            flow: None,
        };
        let scope = self.fetch_scope(&fetch.doc);
        self.fetches.map.insert(id, fetch);
        assert!(self.fetches.map.len() <= FETCHES_MAX);
        self.span_scoped(scope, Component::Fetch, "start", 0, "");
        self.serve_fetches();
        Ok(())
    }

    fn dir_circuit(&self, ids: RelayIds) -> Option<CircId> {
        self.circs
            .iter()
            .find(|(_, circ)| {
                circ.purpose == Purpose::Dir && circ.hops.first().is_some_and(|hop| hop.ids == ids)
            })
            .map(|(id, _)| id)
    }

    pub(crate) fn serve_fetches(&mut self) {
        let ready: Vec<FetchId> = self
            .fetches
            .map
            .iter()
            .filter(|(_, fetch)| matches!(fetch.phase, FetchPhase::AwaitCircuit(_)))
            .filter(|(_, fetch)| {
                self.circs
                    .get(fetch.circ)
                    .is_some_and(super::circ::Circ::is_built)
            })
            .map(|(id, _)| *id)
            .collect();
        for id in ready {
            self.begin_dir(id);
        }
    }

    fn begin_dir(&mut self, id: FetchId) {
        let Some((circ, hop)) = self
            .fetches
            .map
            .get(&id)
            .map(|fetch| (fetch.circ, fetch.hop))
        else {
            return;
        };
        let Some(stream_id) = self.open_stream_id(circ, StreamKind::Dir, hop) else {
            return self.fetch_failed(id, FetchError::Circuit(Kind::TransientFailure));
        };
        if let Err(kind) = self.send_relay(circ, hop, RelayCommand::BeginDir, stream_id, &[]) {
            return self.fetch_failed(id, FetchError::Circuit(kind));
        }
        let flow = self.circs.get(circ).and_then(|circ| {
            let cc = circ.cc.as_ref()?;
            Some(StreamFlow::new(cc, &circ.params, 0))
        });
        let now_ms = self.now.mono_ms;
        let Some(fetch) = self.fetches.map.get_mut(&id) else {
            return;
        };
        fetch.flow = flow;
        let phase = core::mem::replace(&mut fetch.phase, PLACEHOLDER);
        let FetchPhase::AwaitCircuit(waiting) = phase else {
            fetch.phase = phase;
            return;
        };
        let early = fetch.doc != Doc::Consensus && !sim_canary!("client-dir-waits-for-connected");
        let (connecting, waited_ms) = waiting.begun(stream_id, now_ms, early);
        fetch.phase = FetchPhase::AwaitConnected(connecting);
        let scope = self.fetch_scope_of(id);
        self.span_scoped(scope, Component::Fetch, "circuit-wait", waited_ms, "");
        if early {
            self.send_request(id, circ, hop, stream_id);
        }
    }

    pub(crate) fn fetch_connected(&mut self, circ: CircId, stream_id: u16) -> bool {
        let Some(id) = self.fetches.find(circ, stream_id) else {
            return false;
        };
        let racing = self
            .fetches
            .map
            .get(&id)
            .is_some_and(|fetch| fetch.doc == Doc::Consensus);
        if racing && self.fetches.reading_doc(&Doc::Consensus, id) {
            self.cancel_fetch(id);
            return true;
        }
        let Some(fetch) = self.fetches.map.get_mut(&id) else {
            return true;
        };
        let phase = core::mem::replace(&mut fetch.phase, PLACEHOLDER);
        let FetchPhase::AwaitConnected(waiting) = phase else {
            fetch.phase = phase;
            self.fetch_failed(id, FetchError::Circuit(Kind::TorProtocolViolation));
            return true;
        };
        let requested = waiting.requested;
        fetch.phase = FetchPhase::Reading(waiting.connected());
        let hop = fetch.hop;
        if racing {
            self.race_won(id);
        }
        if !requested {
            self.send_request(id, circ, hop, stream_id);
        }
        true
    }

    fn send_request(&mut self, id: FetchId, circ: CircId, hop: usize, stream_id: u16) {
        let Some(fetch) = self.fetches.map.get(&id) else {
            return;
        };
        let request = dirclient::request(&request_path(&fetch.doc), fetch.doc.anonymized(), None);
        let data_max = self.circs.data_max(circ, hop, RelayCommand::Data);
        for chunk in request.chunks(data_max) {
            if let Err(kind) = self.send_request_cell(circ, hop, stream_id, chunk) {
                return self.fetch_failed(id, FetchError::Circuit(kind));
            }
        }
    }

    fn send_request_cell(
        &mut self,
        circ: CircId,
        hop: usize,
        stream_id: u16,
        chunk: &[u8],
    ) -> Result<(), Kind> {
        let tag = self.send_relay(circ, hop, RelayCommand::Data, stream_id, chunk)?;
        if sim_canary!("client-fetch-request-skips-window") {
            return Ok(());
        }
        let now_us = self.now_us();
        if let Some(cc) = self.circs.get_mut(circ).and_then(|circ| circ.cc.as_mut()) {
            cc.data_sent(&tag, now_us).map_err(|_| Kind::Internal)?;
        }
        Ok(())
    }

    pub(crate) fn fetch_data(&mut self, circ: CircId, stream_id: u16) -> bool {
        let Some(id) = self.fetches.find(circ, stream_id) else {
            return false;
        };
        let mut bytes = Vec::new();
        self.read_stream(circ, stream_id, &mut bytes);
        let Some(fetch) = self.fetches.map.get_mut(&id) else {
            return true;
        };
        if fetch.body.len() + bytes.len() > RESPONSE_LEN_MAX {
            self.fetch_failed(id, FetchError::TooLarge);
            return true;
        }
        fetch.body.extend_from_slice(&bytes);
        let sendme = fetch.flow.as_mut().is_some_and(StreamFlow::data_received);
        let hop = fetch.hop;
        if sendme
            && let Err(kind) = self.send_relay(circ, hop, RelayCommand::Sendme, stream_id, &[])
        {
            self.fetch_failed(id, FetchError::Circuit(kind));
        }
        true
    }

    pub(crate) fn fetch_ended(&mut self, circ: CircId, stream_id: u16, reason: u8) -> bool {
        let Some(id) = self.fetches.find(circ, stream_id) else {
            return false;
        };
        self.forget_stream(circ, stream_id);
        let Some(fetch) = self.fetches.map.remove(&id) else {
            return true;
        };
        let FetchPhase::Reading(reading) = &fetch.phase else {
            self.defer(Work::FetchDone(
                fetch.doc,
                fetch.source,
                Err(FetchError::Ended(reason)),
            ));
            return true;
        };
        if reason != crate::relay::END_REASON_DONE {
            self.defer(Work::FetchDone(
                fetch.doc,
                fetch.source,
                Err(FetchError::Ended(reason)),
            ));
            return true;
        }
        let fetched_ms = self.now.mono_ms.saturating_sub(reading.started_ms);
        let scope = self.fetch_scope(&fetch.doc);
        self.span_scoped(scope, Component::Fetch, fetch.doc.name(), fetched_ms, "");
        let mut decoded = decode_response(&fetch.body, fetch.doc.anonymized());
        if let (Doc::Consensus, Ok(kept)) = (&fetch.doc, &mut decoded) {
            kept.shrink_to_fit();
        }
        self.defer(Work::FetchDone(fetch.doc, fetch.source, decoded));
        true
    }

    fn fetch_failed(&mut self, id: FetchId, error: FetchError) {
        let Some(fetch) = self.fetches.map.remove(&id) else {
            return;
        };
        if let Some(stream_id) = fetch.phase.stream_id() {
            self.forget_stream(fetch.circ, stream_id);
        }
        let scope = self.fetch_scope(&fetch.doc);
        self.span_scoped(scope, Component::Fetch, "failed", 0, error.kind().name());
        self.defer(Work::FetchDone(fetch.doc, fetch.source, Err(error)));
    }

    pub(crate) fn fetches_lost(&mut self, circ: CircId, kind: Kind) {
        let lost: Vec<FetchId> = self
            .fetches
            .map
            .iter()
            .filter(|(_, fetch)| fetch.circ == circ)
            .map(|(id, _)| *id)
            .collect();
        for id in lost {
            if let Some(fetch) = self.fetches.map.remove(&id) {
                self.defer(Work::FetchDone(
                    fetch.doc,
                    fetch.source,
                    Err(FetchError::Circuit(kind)),
                ));
            }
        }
    }

    pub(crate) fn cancel_boot_fetches(&mut self) {
        let boot: Vec<FetchId> = self
            .fetches
            .map
            .iter()
            .filter(|(_, fetch)| !matches!(fetch.doc, Doc::OnionDescriptor(..)))
            .map(|(id, _)| *id)
            .collect();
        for id in boot {
            self.cancel_fetch(id);
        }
    }

    pub(crate) fn cancel_fetches(&mut self, doc: &Doc, keep: Option<FetchId>) {
        let losers: Vec<FetchId> = self
            .fetches
            .map
            .iter()
            .filter(|(id, fetch)| fetch.doc == *doc && Some(**id) != keep)
            .map(|(id, _)| *id)
            .collect();
        for id in losers {
            self.cancel_fetch(id);
        }
    }

    fn race_won(&mut self, winner: FetchId) {
        let spare = self
            .fetches
            .map
            .iter()
            .filter(|(id, fetch)| **id != winner && fetch.doc == Doc::Consensus)
            .max_by_key(|(_, fetch)| matches!(fetch.phase, FetchPhase::AwaitConnected(_)))
            .map(|(id, _)| *id);
        let unknown = self.certs_unknown();
        let prefetch = !unknown.is_empty() && !sim_canary!("client-certs-after-consensus");
        if let Some(fetch) = spare.and_then(|id| self.fetches.map.get_mut(&id))
            && prefetch
        {
            fetch.doc = Doc::CurrentCerts(unknown);
        }
        self.cancel_fetches(&Doc::Consensus, Some(winner));
    }

    pub(crate) fn cancel_cert_fetches(&mut self) {
        let certs: Vec<FetchId> = self
            .fetches
            .map
            .iter()
            .filter(|(_, fetch)| matches!(fetch.doc, Doc::Certs(_) | Doc::CurrentCerts(_)))
            .map(|(id, _)| *id)
            .collect();
        for id in certs {
            self.cancel_fetch(id);
        }
    }

    fn cancel_fetch(&mut self, id: FetchId) {
        let Some(fetch) = self.fetches.map.remove(&id) else {
            return;
        };
        let scope = self.fetch_scope(&fetch.doc);
        self.span_scoped(scope, Component::Fetch, "cancelled", 0, fetch.doc.name());
        let Some(stream_id) = fetch.phase.stream_id() else {
            return;
        };
        if self.forget_stream(fetch.circ, stream_id) {
            let end = [crate::relay::END_REASON_DONE];
            if let Err(kind) =
                self.send_relay(fetch.circ, fetch.hop, RelayCommand::End, stream_id, &end)
            {
                self.close_circuit(fetch.circ, kind);
            }
        }
    }

    pub(crate) fn expire_fetches(&mut self) {
        sim_canary!("client-fetch-never-expires", {
            return;
        });
        let now_ms = self.now.mono_ms;
        let expired: Vec<FetchId> = self
            .fetches
            .map
            .iter()
            .filter(|(_, fetch)| fetch.deadline_ms <= now_ms)
            .map(|(id, _)| *id)
            .collect();
        for id in expired {
            self.fetch_failed(id, FetchError::Timeout);
        }
    }
}
