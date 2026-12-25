use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::net::{IpAddr, Ipv4Addr, SocketAddr};

use super::args::{
    self, Arguments, Class, Pairs, Params, Pieces, Probe, RSA_ID_LEN, Visit, all_in, b64_fixed,
    contains_str, each_arg, fingerprint, first_hit, next, no_object, object, parse, run_end, split,
    visit_all,
};
use super::authcert::VerifiedAuthCert;
use super::authority::v3idents;
use super::der::MODULUS_OCTETS_MAX;
use super::lex::{
    Args, Item, Lexer, Netdoc, Repeated, Section, has_suffix, parse_single, repeated, section,
};
use super::protover::{Protocols, Strictness};
use super::time;
use super::{
    ADDRESSES_MAX, AUTHORITY_ENTRIES_MAX, CONSENSUS_LEN_MAX, FLAGS_MAX, POST_VALID_TOLERANCE_S,
    PRE_VALID_TOLERANCE_S, ParseError, RELAYS_MAX, SIGNATURES_MAX, VERSIONS_MAX, VerifyError,
};

const VALID_PROTOCOLS_LEN_MAX: usize = 32;
const INTRO: &str = "network-status-version";
const SIGNATURE: &str = "directory-signature";
const DIR_SOURCE: &str = "dir-source";
const ROUTER: &str = "r";
const FOOTER: &str = "directory-footer";
const LEGACY_SUFFIX: &str = "-legacy";
const SIGNATURE_LABEL: &str = "SIGNATURE";
const SHARED_RANDOM_LEN: usize = 32;
const MD_DIGEST_LEN: usize = 32;
const SHA1_LEN: usize = 20;
const SHA256_LEN: usize = 32;
const NICKNAME_LEN_MAX: usize = 19;

pub mod flags {
    pub(crate) const AUTHORITY: u16 = 1 << 0;
    pub const BAD_EXIT: u16 = 1 << 1;
    pub const EXIT: u16 = 1 << 2;
    pub const FAST: u16 = 1 << 3;
    pub const GUARD: u16 = 1 << 4;
    pub const HSDIR: u16 = 1 << 5;
    pub const MIDDLE_ONLY: u16 = 1 << 6;
    pub const NO_ED_CONSENSUS: u16 = 1 << 7;
    pub const STABLE: u16 = 1 << 8;
    pub(crate) const STALE_DESC: u16 = 1 << 9;
    pub(crate) const RUNNING: u16 = 1 << 10;
    pub(crate) const VALID: u16 = 1 << 11;
    pub const V2DIR: u16 = 1 << 12;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharedRandom {
    pub reveals: u8,
    pub value: [u8; SHARED_RANDOM_LEN],
    pub timestamp_s: Option<i64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirSource<'a> {
    pub nickname: &'a str,
    pub identity: [u8; RSA_ID_LEN],
    pub hostname: &'a str,
    pub ip: IpAddr,
    pub dir_port: u16,
    pub or_port: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Authority<'a> {
    pub source: DirSource<'a>,
    pub contact: &'a str,
    pub vote_digest: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Weight {
    Measured(u32),
    Unmeasured(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouterStatus<'a> {
    pub nickname: &'a str,
    pub rsa_identity: [u8; RSA_ID_LEN],
    pub ipv4: Ipv4Addr,
    pub or_port: u16,
    pub dir_port: u16,
    pub addresses: Vec<SocketAddr>,
    pub flags: u16,
    pub version: Option<&'a str>,
    pub weight: Weight,
    pub md_digest: [u8; MD_DIGEST_LEN],
    protocols: &'a str,
}

impl<'a> RouterStatus<'a> {
    pub fn protocols(&self) -> Protocols<'a> {
        Protocols::parse(self.protocols, Strictness::TorCompatible).unwrap_or_default()
    }

    pub(crate) fn protocols_text(&self) -> &'a str {
        self.protocols
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DigestAlgorithm<'a> {
    Sha1,
    Sha256,
    Unknown(&'a str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signature<'a> {
    pub algorithm: DigestAlgorithm<'a>,
    pub identity: [u8; RSA_ID_LEN],
    pub signing_key_digest: [u8; RSA_ID_LEN],
    data: &'a str,
    keyword_and_separator: &'a str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Consensus<'a> {
    pub consensus_method: u32,
    pub valid_after_s: i64,
    pub fresh_until_s: i64,
    pub valid_until_s: i64,
    pub vote_delay_s: u32,
    pub dist_delay_s: u32,
    pub client_versions: BTreeSet<&'a str>,
    pub server_versions: BTreeSet<&'a str>,
    pub known_flags: u16,
    pub params: Params<'a>,
    pub shared_random_previous: Option<SharedRandom>,
    pub shared_random_current: Option<SharedRandom>,
    pub authorities: Vec<Authority<'a>>,
    pub superseded_authorities: Vec<DirSource<'a>>,
    pub relays: Vec<RouterStatus<'a>>,
    pub bandwidth_weights: Params<'a>,
    pub signatures: Vec<Signature<'a>>,
    protocols: [&'a str; PROTOCOL_ITEMS],
    signed: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lifetime {
    pub valid_after_s: i64,
    pub fresh_until_s: i64,
    pub valid_until_s: i64,
}

impl Lifetime {
    pub fn parse(text: &str) -> Result<Self, ParseError> {
        if text.len() > CONSENSUS_LEN_MAX {
            return Err(ParseError::TooLarge);
        }
        let mut lexer = Lexer::new(text);
        let header = parse_header(&mut lexer)?;
        Ok(Self {
            valid_after_s: required(header.valid_after_s, "valid-after")?,
            fresh_until_s: required(header.fresh_until_s, "fresh-until")?,
            valid_until_s: required(header.valid_until_s, "valid-until")?,
        })
    }
}

const PROTOCOL_ITEMS: usize = 4;

impl<'a> Consensus<'a> {
    pub fn parse(text: &'a str) -> Result<Self, ParseError> {
        parse_single(text, CONSENSUS_LEN_MAX)
    }

    pub fn recommended_client_protocols(&self) -> Protocols<'a> {
        self.protocols_at(0)
    }

    pub fn required_client_protocols(&self) -> Protocols<'a> {
        self.protocols_at(1)
    }

    pub fn recommended_relay_protocols(&self) -> Protocols<'a> {
        self.protocols_at(2)
    }

    pub fn required_relay_protocols(&self) -> Protocols<'a> {
        self.protocols_at(3)
    }

    fn protocols_at(&self, index: usize) -> Protocols<'a> {
        let text = self.protocols.get(index).copied().unwrap_or("");
        Protocols::parse(text, Strictness::Strict).unwrap_or_default()
    }

    pub fn relay(&self, rsa_identity: &[u8; RSA_ID_LEN]) -> Option<&RouterStatus<'a>> {
        self.relays
            .binary_search_by(|relay| relay.rsa_identity.cmp(rsa_identity))
            .ok()
            .and_then(|index| self.relays.get(index))
    }

    pub fn verify(&self, certs: &[VerifiedAuthCert<'_>], now_s: u64) -> Result<(), VerifyError> {
        self.verify_signatures(certs)?;
        self.check_lifetime(now_s)
    }

    pub(crate) fn verify_signatures(
        &self,
        certs: &[VerifiedAuthCert<'_>],
    ) -> Result<(), VerifyError> {
        self.verify_signatures_by(certs, &v3idents())
    }

    pub fn check_lifetime(&self, now_s: u64) -> Result<(), VerifyError> {
        #[expect(
            clippy::manual_unwrap_or,
            reason = "Aeneas takes a match, not a combinator"
        )]
        let now_s = match i64::try_from(now_s) {
            Ok(now_s) => now_s,
            Err(_) => i64::MAX,
        };
        let start_s = self
            .valid_after_s
            .saturating_sub(i64::from(self.dist_delay_s))
            .saturating_sub(if sim_canary!("client-no-skew-tolerance") {
                0
            } else {
                PRE_VALID_TOLERANCE_S
            });
        let end_s = self.valid_until_s.saturating_add(POST_VALID_TOLERANCE_S);
        if now_s < start_s {
            Err(VerifyError::NotYetValid)
        } else if now_s > end_s {
            Err(VerifyError::Expired)
        } else {
            Ok(())
        }
    }

    pub fn verify_signatures_by(
        &self,
        certs: &[VerifiedAuthCert<'_>],
        authorities: &[[u8; RSA_ID_LEN]],
    ) -> Result<(), VerifyError> {
        if authorities.is_empty() || authorities.len() > AUTHORITY_ENTRIES_MAX {
            return Err(VerifyError::UntrustedAuthority);
        }
        let digests = Digests::new(self);
        let mut counter = Counter {
            signed: [false; AUTHORITY_ENTRIES_MAX],
            authorities,
            certs,
            digests: &digests,
            signatures: &self.signatures,
        };
        visit_all(&mut counter, self.signatures.len());
        let valid = signed_count(&counter.signed);
        let needed = authorities.len() / 2 + 1;
        if valid >= needed {
            return Ok(());
        }
        Err(VerifyError::InsufficientSignatures {
            valid: u8::try_from(valid).unwrap_or(u8::MAX),
            needed: u8::try_from(needed).unwrap_or(u8::MAX),
        })
    }
}

fn authority_index(authorities: &[[u8; RSA_ID_LEN]], identity: [u8; RSA_ID_LEN]) -> Option<usize> {
    let mut found = None;
    let mut index = 0;
    // Bound: at most `authorities.len()` passes.
    while found.is_none() && index < authorities.len() {
        if let Some(entry) = authorities.get(index)
            && *entry == identity
        {
            found = Some(index);
        }
        index += 1;
    }
    found
}

struct CertProbe<'c, 'd> {
    certs: &'c [VerifiedAuthCert<'d>],
    identity: [u8; RSA_ID_LEN],
    signing_key_digest: [u8; RSA_ID_LEN],
}

impl Probe for CertProbe<'_, '_> {
    fn hit(&self, index: usize) -> bool {
        match self.certs.get(index) {
            Some(cert) => {
                cert.identity() == self.identity
                    && cert.signing_key_digest() == self.signing_key_digest
            }
            None => false,
        }
    }
}

fn signed_count(signed: &[bool; AUTHORITY_ENTRIES_MAX]) -> usize {
    let mut valid: usize = 0;
    let mut slot = 0;
    // Bound: AUTHORITY_ENTRIES_MAX passes.
    while slot < AUTHORITY_ENTRIES_MAX {
        if let Some(&true) = signed.get(slot) {
            valid += 1;
        }
        slot += 1;
    }
    valid
}

fn is_unsigned(signed: &[bool; AUTHORITY_ENTRIES_MAX], index: usize) -> bool {
    matches!(signed.get(index), Some(false))
}

struct Counter<'v, 'c, 'd> {
    signed: [bool; AUTHORITY_ENTRIES_MAX],
    authorities: &'v [[u8; RSA_ID_LEN]],
    certs: &'v [VerifiedAuthCert<'c>],
    digests: &'v Digests,
    signatures: &'v [Signature<'d>],
}

impl Counter<'_, '_, '_> {
    fn count(&mut self, signature: Signature<'_>) {
        let Some(index) = authority_index(self.authorities, signature.identity) else {
            return;
        };
        if !is_unsigned(&self.signed, index) {
            return;
        }
        let Some(digest) = self.digests.get(signature.algorithm) else {
            return;
        };
        let probe = CertProbe {
            certs: self.certs,
            identity: signature.identity,
            signing_key_digest: signature.signing_key_digest,
        };
        let Some(cert_at) = first_hit(&probe, self.certs.len()) else {
            return;
        };
        if let Some(cert) = self.certs.get(cert_at)
            && signature_verifies(cert, digest, signature.data)
            && let Some(slot) = self.signed.get_mut(index)
        {
            *slot = true;
        }
    }
}

impl Visit for Counter<'_, '_, '_> {
    fn visit(&mut self, index: usize) {
        if let Some(&signature) = self.signatures.get(index) {
            self.count(signature);
        }
    }
}

fn signature_verifies(cert: &VerifiedAuthCert<'_>, digest: &[u8], data: &str) -> bool {
    let mut signature = [0; MODULUS_OCTETS_MAX];
    match args::object_bytes(data, &mut signature) {
        Some(len) => {
            if len > signature.len() {
                return false;
            }
            match signature.get(..len) {
                Some(signature) => cert.signing_key_verifies(digest, signature),
                None => false,
            }
        }
        None => false,
    }
}

struct Digests {
    sha1: Option<[u8; SHA1_LEN]>,
    sha256: Option<[u8; SHA256_LEN]>,
}

fn algorithm_code(algorithm: DigestAlgorithm<'_>) -> u8 {
    match algorithm {
        DigestAlgorithm::Sha1 => 1,
        DigestAlgorithm::Sha256 => 2,
        DigestAlgorithm::Unknown(_) => 0,
    }
}

struct AlgorithmProbe<'c, 'd> {
    signatures: &'c [Signature<'d>],
    algorithm: u8,
}

impl Probe for AlgorithmProbe<'_, '_> {
    fn hit(&self, index: usize) -> bool {
        match self.signatures.get(index) {
            Some(&signature) => algorithm_code(signature.algorithm) == self.algorithm,
            None => false,
        }
    }
}

fn signed_tail(consensus: &Consensus<'_>, algorithm: u8) -> Option<usize> {
    let probe = AlgorithmProbe {
        signatures: &consensus.signatures,
        algorithm,
    };
    first_hit(&probe, consensus.signatures.len())
}

fn sha1_of(consensus: &Consensus<'_>, at: usize) -> Option<[u8; SHA1_LEN]> {
    match consensus.signatures.get(at) {
        Some(signature) => {
            let mut hasher = sha1::Sha1::new();
            hasher.update(consensus.signed.as_bytes());
            hasher.update(signature.keyword_and_separator.as_bytes());
            Some(hasher.finalize())
        }
        None => None,
    }
}

fn sha256_of(consensus: &Consensus<'_>, at: usize) -> Option<[u8; SHA256_LEN]> {
    match consensus.signatures.get(at) {
        Some(signature) => {
            let mut hasher = sha2_hmac::Sha256::new();
            hasher.update(consensus.signed.as_bytes());
            hasher.update(signature.keyword_and_separator.as_bytes());
            Some(hasher.finalize())
        }
        None => None,
    }
}

impl Digests {
    fn new(consensus: &Consensus<'_>) -> Self {
        Self {
            sha1: match signed_tail(consensus, 1) {
                Some(at) => sha1_of(consensus, at),
                None => None,
            },
            sha256: match signed_tail(consensus, 2) {
                Some(at) => sha256_of(consensus, at),
                None => None,
            },
        }
    }

    fn get(&self, algorithm: DigestAlgorithm<'_>) -> Option<&[u8]> {
        match algorithm {
            DigestAlgorithm::Sha1 => match &self.sha1 {
                Some(digest) => Some(digest),
                None => None,
            },
            DigestAlgorithm::Sha256 => match &self.sha256 {
                Some(digest) => Some(digest),
                None => None,
            },
            DigestAlgorithm::Unknown(_) => None,
        }
    }
}

fn next_item<'a>(lexer: &mut Lexer<'a>) -> Result<Item<'a>, ParseError> {
    lexer.next_item()?.ok_or(ParseError::Keyword)
}

fn is_section_stop(keyword: &str) -> bool {
    matches!(keyword, INTRO | SIGNATURE | DIR_SOURCE | ROUTER | FOOTER)
}

fn parse_header<'a>(lexer: &mut Lexer<'a>) -> Result<Header<'a>, ParseError> {
    let intro = lexer.next_item()?.ok_or(ParseError::EmptyDocument)?;
    if intro.keyword != INTRO {
        return Err(ParseError::WrongDocumentType);
    }
    version(intro)?;
    let mut header = Header::default();
    section(lexer, &mut header)?;
    Ok(header)
}

impl<'a> Netdoc<'a> for Consensus<'a> {
    fn is_intro(keyword: &str) -> bool {
        keyword == INTRO
    }

    fn parse_document(lexer: &mut Lexer<'a>) -> Result<Self, ParseError> {
        parse_document(lexer)
    }
}

fn parse_document<'a>(lexer: &mut Lexer<'a>) -> Result<Consensus<'a>, ParseError> {
    let start = lexer.position();
    let header = parse_header(lexer)?;
    let (authorities, superseded_authorities) = authority_section(lexer)?;
    let relays = routers(lexer)?;
    let bandwidth_weights = footer(lexer)?;
    section(lexer, &mut BeforeSignatures)?;
    let signed = lexer.text_since(start);
    let signatures = signatures(lexer)?;
    header.finish(Body {
        authorities,
        superseded_authorities,
        relays,
        bandwidth_weights,
        signatures,
        signed,
    })
}

fn version(item: Item<'_>) -> Result<(), ParseError> {
    let mut values = item.args();
    if next(&mut values, "network-status-version")? != "3"
        || next(&mut values, "network-status-version")? != "microdesc"
    {
        return Err(ParseError::InvalidArgument("network-status-version"));
    }
    no_object(item, "network-status-version")
}

struct Body<'a> {
    authorities: Vec<Authority<'a>>,
    superseded_authorities: Vec<DirSource<'a>>,
    relays: Vec<RouterStatus<'a>>,
    bandwidth_weights: Params<'a>,
    signatures: Vec<Signature<'a>>,
    signed: &'a str,
}

#[derive(Default)]
struct Header<'a> {
    vote_status: Option<()>,
    consensus_method: Option<u32>,
    valid_after_s: Option<i64>,
    fresh_until_s: Option<i64>,
    valid_until_s: Option<i64>,
    voting_delay_s: Option<(u32, u32)>,
    client_versions: Option<BTreeSet<&'a str>>,
    server_versions: Option<BTreeSet<&'a str>>,
    known_flags: Option<u16>,
    protocols: [Option<&'a str>; PROTOCOL_ITEMS],
    params: Option<Params<'a>>,
    shared_random_previous: Option<SharedRandom>,
    shared_random_current: Option<SharedRandom>,
}

fn once<T>(slot: &mut Option<T>, value: T, keyword: &'static str) -> Result<(), ParseError> {
    if slot.is_some() {
        return Err(ParseError::RepeatedItem(keyword));
    }
    *slot = Some(value);
    Ok(())
}

fn required<T>(slot: Option<T>, keyword: &'static str) -> Result<T, ParseError> {
    match slot {
        Some(value) => Ok(value),
        None => Err(ParseError::MissingItem(keyword)),
    }
}

fn time_arg(values: &mut Args<'_>, keyword: &'static str) -> Result<i64, ParseError> {
    match time::parse(values.next_two_args(), b' ') {
        Ok(time_s) => Ok(time_s),
        Err(_) => Err(ParseError::InvalidArgument(keyword)),
    }
}

impl<'a> Section<'a> for Header<'a> {
    fn stops_at(&self, keyword: &str) -> bool {
        is_section_stop(keyword)
    }

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError> {
        let mut values = item.args();
        match item.keyword {
            "vote-status" => {
                if next(&mut values, "vote-status")? != "consensus" {
                    return Err(ParseError::InvalidArgument("vote-status"));
                }
                once(&mut self.vote_status, (), "vote-status")?;
            }
            "consensus-method" => {
                let method = parse(&mut values, "consensus-method")?;
                once(&mut self.consensus_method, method, "consensus-method")?;
            }
            "valid-after" => {
                let time_s = time_arg(&mut values, "valid-after")?;
                once(&mut self.valid_after_s, time_s, "valid-after")?;
            }
            "fresh-until" => {
                let time_s = time_arg(&mut values, "fresh-until")?;
                once(&mut self.fresh_until_s, time_s, "fresh-until")?;
            }
            "valid-until" => {
                let time_s = time_arg(&mut values, "valid-until")?;
                once(&mut self.valid_until_s, time_s, "valid-until")?;
            }
            "voting-delay" => {
                let vote_s = parse(&mut values, "voting-delay")?;
                let dist_s = parse(&mut values, "voting-delay")?;
                once(&mut self.voting_delay_s, (vote_s, dist_s), "voting-delay")?;
            }
            "consensus-methods" | "published" => {}
            _ => return self.item_rest(item),
        }
        no_object(item, "consensus header")
    }
}

fn protocol_index(keyword: &str) -> Option<usize> {
    match keyword {
        "recommended-client-protocols" => Some(0),
        "required-client-protocols" => Some(1),
        "recommended-relay-protocols" => Some(2),
        "required-relay-protocols" => Some(3),
        _ => None,
    }
}

impl<'a> Header<'a> {
    fn item_rest(&mut self, item: Item<'a>) -> Result<(), ParseError> {
        let mut values = item.args();
        match item.keyword {
            "client-versions" => {
                let versions = versions(or_empty(values.next_arg()), "client-versions")?;
                once(&mut self.client_versions, versions, "client-versions")?;
            }
            "server-versions" => {
                let versions = versions(or_empty(values.next_arg()), "server-versions")?;
                once(&mut self.server_versions, versions, "server-versions")?;
            }
            "known-flags" => {
                let known = flag_bits(&mut values, 0, "known-flags")?;
                once(&mut self.known_flags, known, "known-flags")?;
            }
            "params" => {
                let params = Params::parse(values.remaining(), "params")?;
                once(&mut self.params, params, "params")?;
            }
            "shared-rand-previous-value" => {
                let value = shared_random(&mut values, "shared-rand-previous-value")?;
                once(
                    &mut self.shared_random_previous,
                    value,
                    "shared-rand-previous-value",
                )?;
            }
            "shared-rand-current-value" => {
                let value = shared_random(&mut values, "shared-rand-current-value")?;
                once(
                    &mut self.shared_random_current,
                    value,
                    "shared-rand-current-value",
                )?;
            }
            keyword => {
                let Some(index) = protocol_index(keyword) else {
                    return Ok(());
                };
                let text = values.remaining();
                protocols(text, Strictness::Strict, "protocols")?;
                match self.protocols.get_mut(index) {
                    Some(slot) => once(slot, text, "protocols")?,
                    None => return Err(ParseError::Keyword),
                }
            }
        }
        no_object(item, "consensus header")
    }

    fn finish(self, body: Body<'a>) -> Result<Consensus<'a>, ParseError> {
        required(self.vote_status, "vote-status")?;
        let (vote_delay_s, dist_delay_s) = required(self.voting_delay_s, "voting-delay")?;
        let [first, second, third, fourth] = self.protocols;
        let protocols = [
            or_empty(first),
            or_empty(second),
            or_empty(third),
            or_empty(fourth),
        ];
        Ok(Consensus {
            consensus_method: required(self.consensus_method, "consensus-method")?,
            valid_after_s: required(self.valid_after_s, "valid-after")?,
            fresh_until_s: required(self.fresh_until_s, "fresh-until")?,
            valid_until_s: required(self.valid_until_s, "valid-until")?,
            vote_delay_s,
            dist_delay_s,
            client_versions: or_default(self.client_versions),
            server_versions: or_default(self.server_versions),
            known_flags: required(self.known_flags, "known-flags")?,
            params: or_default(self.params),
            shared_random_previous: self.shared_random_previous,
            shared_random_current: self.shared_random_current,
            authorities: body.authorities,
            superseded_authorities: body.superseded_authorities,
            relays: body.relays,
            bandwidth_weights: body.bandwidth_weights,
            signatures: body.signatures,
            protocols,
            signed: body.signed,
        })
    }
}

fn protocols(text: &str, strictness: Strictness, field: &'static str) -> Result<(), ParseError> {
    match Protocols::parse(text, strictness) {
        Ok(_) => Ok(()),
        Err(super::protover::ProtocolsError::Invalid) => Err(ParseError::InvalidArgument(field)),
        Err(super::protover::ProtocolsError::TooMany) => Err(ParseError::TooMany(field)),
    }
}

#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Aeneas takes a match, not a combinator"
)]
fn or_empty(text: Option<&str>) -> &str {
    match text {
        Some(text) => text,
        None => "",
    }
}

#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Aeneas takes a match, not a combinator"
)]
fn or_default<T: Default>(slot: Option<T>) -> T {
    match slot {
        Some(value) => value,
        None => T::default(),
    }
}

fn has_whitespace(text: &str) -> bool {
    text.chars().any(char::is_whitespace)
}

fn insert_version<'a>(set: &mut BTreeSet<&'a str>, version: &'a str) -> bool {
    set.insert(version)
}

struct VersionParser<'a> {
    set: BTreeSet<&'a str>,
    field: &'static str,
}

impl<'a> Pieces<'a> for VersionParser<'a> {
    type Error = ParseError;

    fn piece(&mut self, text: &'a str, start: usize, end: usize) -> Result<(), ParseError> {
        let version = text.get(start..end).unwrap_or("");
        if has_whitespace(version) || !insert_version(&mut self.set, version) {
            return Err(ParseError::InvalidArgument(self.field));
        }
        if self.set.len() > VERSIONS_MAX {
            return Err(ParseError::TooMany(self.field));
        }
        Ok(())
    }
}

fn versions<'a>(text: &'a str, field: &'static str) -> Result<BTreeSet<&'a str>, ParseError> {
    let mut parser = VersionParser {
        set: BTreeSet::new(),
        field,
    };
    split(text, b',', true, &mut parser)?;
    Ok(parser.set)
}

fn flag_bit(flag: &str) -> u16 {
    match flag {
        "Authority" => flags::AUTHORITY,
        "BadExit" => flags::BAD_EXIT,
        "Exit" => flags::EXIT,
        "Fast" => flags::FAST,
        "Guard" => flags::GUARD,
        "HSDir" => flags::HSDIR,
        "MiddleOnly" => flags::MIDDLE_ONLY,
        "NoEdConsensus" => flags::NO_ED_CONSENSUS,
        "Stable" => flags::STABLE,
        "StaleDesc" => flags::STALE_DESC,
        "Running" => flags::RUNNING,
        "Valid" => flags::VALID,
        "V2Dir" => flags::V2DIR,
        _ => 0,
    }
}

struct Flags<'a> {
    bits: u16,
    previous: Option<&'a str>,
    count: usize,
    field: &'static str,
}

impl<'a> Arguments<'a> for Flags<'a> {
    fn argument(&mut self, flag: &'a str) -> Result<(), ParseError> {
        if let Some(previous) = self.previous
            && previous.cmp(flag) != Ordering::Less
        {
            return Err(ParseError::InvalidArgument(self.field));
        }
        self.count += 1;
        if self.count > FLAGS_MAX {
            return Err(ParseError::TooMany(self.field));
        }
        self.bits |= flag_bit(flag);
        self.previous = Some(flag);
        Ok(())
    }
}

fn flag_bits(values: &mut Args<'_>, implicit: u16, field: &'static str) -> Result<u16, ParseError> {
    let mut flags = Flags {
        bits: implicit,
        previous: None,
        count: 0,
        field,
    };
    each_arg(values, &mut flags)?;
    Ok(flags.bits)
}

fn shared_random(values: &mut Args<'_>, field: &'static str) -> Result<SharedRandom, ParseError> {
    let reveals = parse(values, field)?;
    let Some(value) = b64_fixed(next(values, field)?) else {
        return Err(ParseError::InvalidArgument(field));
    };
    let timestamp_s = match values.next_arg() {
        Some(text) => match time::parse(text, b'T') {
            Ok(time_s) => Some(time_s),
            Err(_) => return Err(ParseError::InvalidArgument(field)),
        },
        None => None,
    };
    Ok(SharedRandom {
        reveals,
        value,
        timestamp_s,
    })
}

struct AuthoritySection<'a> {
    authorities: Vec<Authority<'a>>,
    superseded: Vec<DirSource<'a>>,
}

impl<'a> Repeated<'a> for AuthoritySection<'a> {
    fn entry(&mut self, mut lexer: Lexer<'a>) -> Result<Lexer<'a>, ParseError> {
        if self.authorities.len() + self.superseded.len() >= AUTHORITY_ENTRIES_MAX {
            return Err(ParseError::TooMany("dir-source"));
        }
        let Some(nickname) = second_word(or_empty(lexer.peek_line_text())) else {
            return Err(ParseError::MissingArgument("dir-source"));
        };
        let item = next_item(&mut lexer)?;
        if has_suffix(nickname, LEGACY_SUFFIX) {
            self.superseded.push(legacy_dir_source(item)?);
        } else {
            self.authorities.push(authority_entry(&mut lexer, item)?);
        }
        Ok(lexer)
    }
}

fn second_word(line: &str) -> Option<&str> {
    let bytes = line.as_bytes();
    let first_start = run_end(bytes, 0, Class::AsciiSpace, true);
    let first_end = run_end(bytes, first_start, Class::AsciiSpace, false);
    let second_start = run_end(bytes, first_end, Class::AsciiSpace, true);
    if second_start >= bytes.len() {
        return None;
    }
    let second_end = run_end(bytes, second_start, Class::AsciiSpace, false);
    line.get(second_start..second_end)
}

fn authority_section<'a>(
    lexer: &mut Lexer<'a>,
) -> Result<(Vec<Authority<'a>>, Vec<DirSource<'a>>), ParseError> {
    let mut section = AuthoritySection {
        authorities: Vec::new(),
        superseded: Vec::new(),
    };
    repeated(lexer, DIR_SOURCE, &mut section)?;
    if section.authorities.is_empty() {
        return Err(ParseError::MissingItem("dir-source"));
    }
    Ok((section.authorities, section.superseded))
}

fn dir_source_rest<'a>(
    values: &mut Args<'a>,
    nickname: &'a str,
) -> Result<DirSource<'a>, ParseError> {
    let Some(identity) = fingerprint(next(values, "dir-source")?) else {
        return Err(ParseError::InvalidArgument("dir-source"));
    };
    let hostname = next(values, "dir-source")?;
    if hostname.parse::<IpAddr>().is_err() && !valid_hostname(hostname) {
        return Err(ParseError::InvalidArgument("dir-source"));
    }
    Ok(DirSource {
        nickname,
        identity,
        hostname,
        ip: parse(values, "dir-source")?,
        dir_port: parse(values, "dir-source")?,
        or_port: parse(values, "dir-source")?,
    })
}

fn legacy_dir_source(item: Item<'_>) -> Result<DirSource<'_>, ParseError> {
    let mut values = item.args();
    let raw = next(&mut values, "dir-source")?;
    let source = dir_source_rest(&mut values, raw)?;
    no_object(item, "dir-source")?;
    if !has_suffix(raw, LEGACY_SUFFIX) {
        return Err(ParseError::InvalidArgument("dir-source"));
    }
    let real = raw.get(..raw.len() - LEGACY_SUFFIX.len()).unwrap_or("");
    if valid_nickname(real) {
        Ok(source)
    } else {
        Err(ParseError::InvalidArgument("dir-source"))
    }
}

#[derive(Default)]
struct AuthorityItems<'a> {
    contact: Option<&'a str>,
    vote_digest: Option<&'a str>,
}

fn trim_whitespace_start(text: &str) -> &str {
    text.trim_start()
}

impl<'a> Section<'a> for AuthorityItems<'a> {
    fn stops_at(&self, keyword: &str) -> bool {
        is_section_stop(keyword)
    }

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError> {
        let mut values = item.args();
        match item.keyword {
            "contact" => {
                no_object(item, "contact")?;
                let contact = trim_whitespace_start(values.remaining());
                once(&mut self.contact, contact, "contact")
            }
            "vote-digest" => {
                no_object(item, "vote-digest")?;
                let digest = next(&mut values, "vote-digest")?;
                if !args::is_hex_bytes(digest) {
                    return Err(ParseError::InvalidArgument("vote-digest"));
                }
                once(&mut self.vote_digest, digest, "vote-digest")
            }
            _ => Ok(()),
        }
    }
}

fn authority_entry<'a>(
    lexer: &mut Lexer<'a>,
    intro: Item<'a>,
) -> Result<Authority<'a>, ParseError> {
    let mut values = intro.args();
    let nickname = next(&mut values, "dir-source")?;
    if !valid_nickname(nickname) {
        return Err(ParseError::InvalidArgument("dir-source"));
    }
    let source = dir_source_rest(&mut values, nickname)?;
    no_object(intro, "dir-source")?;
    let mut items = AuthorityItems::default();
    section(lexer, &mut items)?;
    Ok(Authority {
        source,
        contact: required(items.contact, "contact")?,
        vote_digest: required(items.vote_digest, "vote-digest")?,
    })
}

pub(crate) fn valid_nickname(nickname: &str) -> bool {
    matches!(nickname.len(), 1..=NICKNAME_LEN_MAX) && all_in(nickname, Class::Alnum)
}

fn valid_hostname(hostname: &str) -> bool {
    crate::target::is_hostname(hostname) && !all_in(hostname, Class::DigitDot)
}

struct Routers<'a> {
    relays: Vec<RouterStatus<'a>>,
    scan: RouterScan<'a>,
}

impl<'a> Repeated<'a> for Routers<'a> {
    fn entry(&mut self, mut lexer: Lexer<'a>) -> Result<Lexer<'a>, ParseError> {
        if self.relays.len() >= RELAYS_MAX {
            return Err(ParseError::TooMany("r"));
        }
        let relay = router_status(&mut lexer, &mut self.scan)?;
        if let Some(last) = self.relays.last()
            && last.rsa_identity >= relay.rsa_identity
        {
            return Err(ParseError::RelaysOutOfOrder);
        }
        self.relays.push(relay);
        Ok(lexer)
    }
}

fn routers<'a>(lexer: &mut Lexer<'a>) -> Result<Vec<RouterStatus<'a>>, ParseError> {
    let mut routers = Routers {
        relays: Vec::new(),
        scan: RouterScan {
            valid: Vec::new(),
            items: RouterItems::default(),
        },
    };
    routers.relays.reserve_exact(router_lines(lexer.rest()));
    routers.scan.valid.reserve_exact(VALID_PROTOCOLS_LEN_MAX);
    repeated(lexer, ROUTER, &mut routers)?;
    Ok(routers.relays)
}

fn router_lines(rest: &str) -> usize {
    let first = usize::from(rest.starts_with("r "));
    let later = rest.matches("\nr ").take(RELAYS_MAX).count();
    (first + later).min(RELAYS_MAX)
}

#[derive(Default)]
struct RouterItems<'a> {
    md_digest: Option<[u8; MD_DIGEST_LEN]>,
    addresses: Vec<SocketAddr>,
    flags: Option<u16>,
    version: Option<&'a str>,
    protocols: Option<&'a str>,
    weight: Option<Pairs<'a, u32>>,
}

struct RouterScan<'a> {
    valid: Vec<&'a str>,
    items: RouterItems<'a>,
}

impl<'a> RouterScan<'a> {
    fn check(&mut self, text: &'a str) -> Result<(), ParseError> {
        if contains_str(&self.valid, text) {
            return Ok(());
        }
        protocols(text, Strictness::TorCompatible, "pr")?;
        if self.valid.len() < VALID_PROTOCOLS_LEN_MAX {
            self.valid.push(text);
        }
        Ok(())
    }
}

fn router_status<'a>(
    lexer: &mut Lexer<'a>,
    scan: &mut RouterScan<'a>,
) -> Result<RouterStatus<'a>, ParseError> {
    let intro = next_item(lexer)?;
    let mut values = intro.args();
    let nickname = next(&mut values, "r")?;
    if !valid_nickname(nickname) {
        return Err(ParseError::InvalidArgument("r"));
    }
    let Some(rsa_identity) = b64_fixed(next(&mut values, "r")?) else {
        return Err(ParseError::InvalidArgument("r"));
    };
    next(&mut values, "r")?;
    next(&mut values, "r")?;
    let ipv4 = parse(&mut values, "r")?;
    let or_port = parse(&mut values, "r")?;
    let dir_port = parse(&mut values, "r")?;
    no_object(intro, "r")?;
    scan.items = RouterItems::default();
    section(lexer, scan)?;
    let items = core::mem::take(&mut scan.items);
    Ok(RouterStatus {
        nickname,
        rsa_identity,
        ipv4,
        or_port,
        dir_port,
        addresses: items.addresses,
        flags: required(items.flags, "s")?,
        version: items.version,
        weight: weight(items.weight)?,
        md_digest: required(items.md_digest, "m")?,
        protocols: required(items.protocols, "pr")?,
    })
}

impl<'a> Section<'a> for RouterScan<'a> {
    fn stops_at(&self, keyword: &str) -> bool {
        is_section_stop(keyword)
    }

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError> {
        let mut values = item.args();
        match item.keyword {
            "m" => {
                let Some(digest) = b64_fixed(next(&mut values, "m")?) else {
                    return Err(ParseError::InvalidArgument("m"));
                };
                once(&mut self.items.md_digest, digest, "m")?;
            }
            "a" => {
                if self.items.addresses.len() >= ADDRESSES_MAX {
                    return Err(ParseError::TooMany("a"));
                }
                self.items.addresses.push(parse(&mut values, "a")?);
            }
            "s" => {
                let implicit = flags::RUNNING | flags::VALID;
                let bits = flag_bits(&mut values, implicit, "s")?;
                once(&mut self.items.flags, bits, "s")?;
            }
            "v" => once(&mut self.items.version, values.remaining(), "v")?,
            "pr" => {
                let text = values.remaining();
                self.check(text)?;
                once(&mut self.items.protocols, text, "pr")?;
            }
            "w" => {
                let params = args::param_values(values.remaining(), "w")?;
                once(&mut self.items.weight, params, "w")?;
            }
            "p" | "id" | "stats" => {}
            _ => return Ok(()),
        }
        no_object(item, "router status")
    }
}

fn weight(params: Option<Pairs<'_, u32>>) -> Result<Weight, ParseError> {
    let Some(params) = params else {
        return Ok(Weight::Unmeasured(0));
    };
    let Some(bandwidth) = params.get("Bandwidth") else {
        return Ok(Weight::Unmeasured(0));
    };
    match params.get("Unmeasured") {
        None | Some(0) => Ok(Weight::Measured(bandwidth)),
        Some(1) => Ok(Weight::Unmeasured(bandwidth)),
        Some(_) => Err(ParseError::InvalidArgument("w")),
    }
}

#[derive(Default)]
struct FooterItems<'a> {
    weights: Option<Params<'a>>,
}

impl<'a> Section<'a> for FooterItems<'a> {
    fn stops_at(&self, keyword: &str) -> bool {
        is_section_stop(keyword)
    }

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError> {
        if item.keyword != "bandwidth-weights" {
            return Ok(());
        }
        no_object(item, "bandwidth-weights")?;
        let params = Params::parse(item.args().remaining(), "bandwidth-weights")?;
        once(&mut self.weights, params, "bandwidth-weights")
    }
}

fn is_keyword(found: Option<&str>, keyword: &str) -> bool {
    match found {
        Some(found) => found == keyword,
        None => false,
    }
}

fn footer<'a>(lexer: &mut Lexer<'a>) -> Result<Params<'a>, ParseError> {
    if !is_keyword(lexer.peek_keyword()?, FOOTER) {
        return Err(ParseError::MissingItem("directory-footer"));
    }
    no_object(next_item(lexer)?, "directory-footer")?;
    let mut items = FooterItems::default();
    section(lexer, &mut items)?;
    if is_keyword(lexer.peek_keyword()?, FOOTER) {
        return Err(ParseError::RepeatedItem("directory-footer"));
    }
    Ok(or_default(items.weights))
}

struct BeforeSignatures;

impl<'a> Section<'a> for BeforeSignatures {
    fn stops_at(&self, keyword: &str) -> bool {
        matches!(keyword, INTRO | SIGNATURE)
    }

    fn item(&mut self, _: Item<'a>) -> Result<(), ParseError> {
        Ok(())
    }
}

struct Signatures<'a> {
    found: Vec<Signature<'a>>,
}

impl<'a> Section<'a> for Signatures<'a> {
    fn stops_at(&self, keyword: &str) -> bool {
        keyword == INTRO
    }

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError> {
        if item.keyword != SIGNATURE {
            return Ok(());
        }
        if self.found.len() >= SIGNATURES_MAX {
            return Err(ParseError::TooMany("directory-signature"));
        }
        self.found.push(signature(item)?);
        Ok(())
    }
}

fn signatures<'a>(lexer: &mut Lexer<'a>) -> Result<Vec<Signature<'a>>, ParseError> {
    let mut signatures = Signatures { found: Vec::new() };
    section(lexer, &mut signatures)?;
    Ok(signatures.found)
}

fn algorithm(name: &str) -> DigestAlgorithm<'_> {
    match name {
        "sha1" => DigestAlgorithm::Sha1,
        "sha256" => DigestAlgorithm::Sha256,
        other => DigestAlgorithm::Unknown(other),
    }
}

fn first_is_hex(mut values: Args<'_>) -> bool {
    match values.next_arg() {
        Some(arg) => all_in(arg, Class::Hex),
        None => false,
    }
}

fn signature(item: Item<'_>) -> Result<Signature<'_>, ParseError> {
    let mut values = item.args();
    let looks_like_fingerprint = first_is_hex(values);
    let algorithm = if looks_like_fingerprint {
        DigestAlgorithm::Sha1
    } else {
        algorithm(next(&mut values, "directory-signature")?)
    };
    let Some(identity) = fingerprint(next(&mut values, "directory-signature")?) else {
        return Err(ParseError::InvalidArgument("directory-signature"));
    };
    let Some(signing_key_digest) = fingerprint(next(&mut values, "directory-signature")?) else {
        return Err(ParseError::InvalidArgument("directory-signature"));
    };
    let data = object(
        item,
        "directory-signature",
        SIGNATURE_LABEL,
        SIGNATURE_LABEL,
    )?;
    if args::object_len(data).is_none() {
        return Err(ParseError::ObjectData("directory-signature"));
    }
    Ok(Signature {
        algorithm,
        identity,
        signing_key_digest,
        data,
        keyword_and_separator: item.keyword_and_separator(),
    })
}
