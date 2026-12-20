use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::net::{IpAddr, Ipv4Addr, SocketAddr};

use super::args::{
    self, Params, RSA_ID_LEN, b64_fixed, fingerprint, next, no_object, object, parse,
};
use super::authcert::VerifiedAuthCert;
use super::authority::AUTHORITIES;
use super::der::MODULUS_OCTETS_MAX;
use super::lex::{Args, Item, Lexer, parse_single};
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

    pub(crate) const NAMES: [(&str, u16); 13] = [
        ("Authority", AUTHORITY),
        ("BadExit", BAD_EXIT),
        ("Exit", EXIT),
        ("Fast", FAST),
        ("Guard", GUARD),
        ("HSDir", HSDIR),
        ("MiddleOnly", MIDDLE_ONLY),
        ("NoEdConsensus", NO_ED_CONSENSUS),
        ("Stable", STABLE),
        ("StaleDesc", STALE_DESC),
        ("Running", RUNNING),
        ("Valid", VALID),
        ("V2Dir", V2DIR),
    ];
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
    protocols: [&'a str; PROTOCOL_ITEMS.len()],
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

const PROTOCOL_ITEMS: [&str; 4] = [
    "recommended-client-protocols",
    "required-client-protocols",
    "recommended-relay-protocols",
    "required-relay-protocols",
];

impl<'a> Consensus<'a> {
    pub fn parse(text: &'a str) -> Result<Self, ParseError> {
        parse_single(text, CONSENSUS_LEN_MAX, parse_document)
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
        let mut trusted = [[0u8; RSA_ID_LEN]; AUTHORITIES.len()];
        for (slot, authority) in trusted.iter_mut().zip(AUTHORITIES.iter()) {
            *slot = authority.v3ident;
        }
        self.verify_signatures_by(certs, &trusted)
    }

    pub fn check_lifetime(&self, now_s: u64) -> Result<(), VerifyError> {
        let now_s = i64::try_from(now_s).unwrap_or(i64::MAX);
        let start_s = self
            .valid_after_s
            .saturating_sub(i64::from(self.dist_delay_s))
            .saturating_sub(PRE_VALID_TOLERANCE_S);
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
        let mut signed = [false; AUTHORITY_ENTRIES_MAX];
        for signature in &self.signatures {
            let Some(index) = authorities
                .iter()
                .position(|v3ident| *v3ident == signature.identity)
            else {
                continue;
            };
            if signed.get(index).copied().unwrap_or(true) {
                continue;
            }
            let Some(digest) = digests.get(signature.algorithm) else {
                continue;
            };
            let Some(cert) = certs.iter().find(|cert| {
                cert.identity() == signature.identity
                    && cert.signing_key_digest() == signature.signing_key_digest
            }) else {
                continue;
            };
            if signature_verifies(cert, digest, signature.data)
                && let Some(slot) = signed.get_mut(index)
            {
                *slot = true;
            }
        }
        let valid = signed.iter().filter(|signed| **signed).count();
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

fn signature_verifies(cert: &VerifiedAuthCert<'_>, digest: &[u8], data: &str) -> bool {
    let mut signature = [0; MODULUS_OCTETS_MAX];
    match args::object_bytes(data, &mut signature) {
        Some(len) if len <= signature.len() => signature
            .get(..len)
            .is_some_and(|signature| cert.signing_key_verifies(digest, signature)),
        _ => false,
    }
}

struct Digests {
    sha1: Option<[u8; SHA1_LEN]>,
    sha256: Option<[u8; SHA256_LEN]>,
}

impl Digests {
    fn new(consensus: &Consensus<'_>) -> Self {
        let first = |wanted: fn(&DigestAlgorithm<'_>) -> bool| {
            consensus
                .signatures
                .iter()
                .find(|signature| wanted(&signature.algorithm))
                .map(|signature| signature.keyword_and_separator)
        };
        Self {
            sha1: first(|algorithm| *algorithm == DigestAlgorithm::Sha1).map(|tail| {
                let mut hasher = sha1::Sha1::new();
                hasher.update(consensus.signed.as_bytes());
                hasher.update(tail.as_bytes());
                hasher.finalize()
            }),
            sha256: first(|algorithm| *algorithm == DigestAlgorithm::Sha256).map(|tail| {
                let mut hasher = sha2_hmac::Sha256::new();
                hasher.update(consensus.signed.as_bytes());
                hasher.update(tail.as_bytes());
                hasher.finalize()
            }),
        }
    }

    fn get(&self, algorithm: DigestAlgorithm<'_>) -> Option<&[u8]> {
        match algorithm {
            DigestAlgorithm::Sha1 => self.sha1.as_ref().map(<[u8; SHA1_LEN]>::as_slice),
            DigestAlgorithm::Sha256 => self.sha256.as_ref().map(<[u8; SHA256_LEN]>::as_slice),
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
    version(&intro)?;
    let mut header = Header::default();
    // Bound: each pass consumes one item of the input, which is finite.
    while let Some(keyword) = lexer.peek_keyword()? {
        if is_section_stop(keyword) {
            break;
        }
        header.item(&next_item(lexer)?)?;
    }
    Ok(header)
}

fn parse_document<'a>(lexer: &mut Lexer<'a>) -> Result<Consensus<'a>, ParseError> {
    let start = lexer.position();
    let header = parse_header(lexer)?;
    let (authorities, superseded_authorities) = authority_section(lexer)?;
    let relays = routers(lexer)?;
    let bandwidth_weights = footer(lexer)?;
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

fn version(item: &Item<'_>) -> Result<(), ParseError> {
    let mut values = item.args();
    if next(&mut values, INTRO)? != "3" || next(&mut values, INTRO)? != "microdesc" {
        return Err(ParseError::InvalidArgument(INTRO));
    }
    no_object(item, INTRO)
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
    protocols: [Option<&'a str>; PROTOCOL_ITEMS.len()],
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
    slot.ok_or(ParseError::MissingItem(keyword))
}

fn time_arg(values: &mut Args<'_>, keyword: &'static str) -> Result<i64, ParseError> {
    time::parse(values.next_two_args(), b' ').map_err(|_| ParseError::InvalidArgument(keyword))
}

impl<'a> Header<'a> {
    fn item(&mut self, item: &Item<'a>) -> Result<(), ParseError> {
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

    fn item_rest(&mut self, item: &Item<'a>) -> Result<(), ParseError> {
        let mut values = item.args();
        match item.keyword {
            "client-versions" => {
                let versions = versions(values.next_arg().unwrap_or(""), "client-versions")?;
                once(&mut self.client_versions, versions, "client-versions")?;
            }
            "server-versions" => {
                let versions = versions(values.next_arg().unwrap_or(""), "server-versions")?;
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
                let Some(index) = PROTOCOL_ITEMS.iter().position(|known| *known == keyword) else {
                    return Ok(());
                };
                let text = values.remaining();
                protocols(text, Strictness::Strict, "protocols")?;
                let slot = self.protocols.get_mut(index).ok_or(ParseError::Keyword)?;
                once(slot, text, "protocols")?;
            }
        }
        no_object(item, "consensus header")
    }

    fn finish(self, body: Body<'a>) -> Result<Consensus<'a>, ParseError> {
        required(self.vote_status, "vote-status")?;
        let (vote_delay_s, dist_delay_s) = required(self.voting_delay_s, "voting-delay")?;
        let [p0, p1, p2, p3] = self.protocols;
        Ok(Consensus {
            consensus_method: required(self.consensus_method, "consensus-method")?,
            valid_after_s: required(self.valid_after_s, "valid-after")?,
            fresh_until_s: required(self.fresh_until_s, "fresh-until")?,
            valid_until_s: required(self.valid_until_s, "valid-until")?,
            vote_delay_s,
            dist_delay_s,
            client_versions: self.client_versions.unwrap_or_default(),
            server_versions: self.server_versions.unwrap_or_default(),
            known_flags: required(self.known_flags, "known-flags")?,
            params: self.params.unwrap_or_default(),
            shared_random_previous: self.shared_random_previous,
            shared_random_current: self.shared_random_current,
            authorities: body.authorities,
            superseded_authorities: body.superseded_authorities,
            relays: body.relays,
            bandwidth_weights: body.bandwidth_weights,
            signatures: body.signatures,
            protocols: [p0, p1, p2, p3].map(Option::unwrap_or_default),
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

fn versions<'a>(text: &'a str, field: &'static str) -> Result<BTreeSet<&'a str>, ParseError> {
    let mut set = BTreeSet::new();
    for version in text.split(',').filter(|version| !version.is_empty()) {
        if version.chars().any(char::is_whitespace) || !set.insert(version) {
            return Err(ParseError::InvalidArgument(field));
        }
        if set.len() > VERSIONS_MAX {
            return Err(ParseError::TooMany(field));
        }
    }
    Ok(set)
}

fn flag_bits(values: &mut Args<'_>, implicit: u16, field: &'static str) -> Result<u16, ParseError> {
    let mut bits = implicit;
    let mut previous: Option<&str> = None;
    let mut count: usize = 0;
    // Bound: FLAGS_MAX arguments, then a typed error.
    while let Some(flag) = values.next_arg() {
        if previous.is_some_and(|previous| previous >= flag) {
            return Err(ParseError::InvalidArgument(field));
        }
        count += 1;
        if count > FLAGS_MAX {
            return Err(ParseError::TooMany(field));
        }
        if let Some((_, bit)) = flags::NAMES.iter().find(|(name, _)| *name == flag) {
            bits |= bit;
        }
        previous = Some(flag);
    }
    Ok(bits)
}

fn shared_random(values: &mut Args<'_>, field: &'static str) -> Result<SharedRandom, ParseError> {
    let reveals = parse(values, field)?;
    let value = b64_fixed(next(values, field)?).ok_or(ParseError::InvalidArgument(field))?;
    let timestamp_s = match values.next_arg() {
        Some(text) => {
            Some(time::parse(text, b'T').map_err(|_| ParseError::InvalidArgument(field))?)
        }
        None => None,
    };
    Ok(SharedRandom {
        reveals,
        value,
        timestamp_s,
    })
}

fn authority_section<'a>(
    lexer: &mut Lexer<'a>,
) -> Result<(Vec<Authority<'a>>, Vec<DirSource<'a>>), ParseError> {
    let mut authorities = Vec::new();
    let mut superseded = Vec::new();
    // Bound: AUTHORITY_ENTRIES_MAX entries, then a typed error.
    while lexer.peek_keyword()? == Some(DIR_SOURCE) {
        if authorities.len() + superseded.len() >= AUTHORITY_ENTRIES_MAX {
            return Err(ParseError::TooMany(DIR_SOURCE));
        }
        let line = lexer.peek_line_text().unwrap_or("");
        let nickname = line
            .split_ascii_whitespace()
            .nth(1)
            .ok_or(ParseError::MissingArgument(DIR_SOURCE))?;
        let item = next_item(lexer)?;
        if nickname.ends_with(LEGACY_SUFFIX) {
            superseded.push(legacy_dir_source(&item)?);
        } else {
            authorities.push(authority_entry(lexer, &item)?);
        }
    }
    if authorities.is_empty() {
        return Err(ParseError::MissingItem(DIR_SOURCE));
    }
    Ok((authorities, superseded))
}

fn dir_source_rest<'a>(
    values: &mut Args<'a>,
    nickname: &'a str,
) -> Result<DirSource<'a>, ParseError> {
    let identity =
        fingerprint(next(values, DIR_SOURCE)?).ok_or(ParseError::InvalidArgument(DIR_SOURCE))?;
    let hostname = next(values, DIR_SOURCE)?;
    if hostname.parse::<IpAddr>().is_err() && !valid_hostname(hostname) {
        return Err(ParseError::InvalidArgument(DIR_SOURCE));
    }
    Ok(DirSource {
        nickname,
        identity,
        hostname,
        ip: parse(values, DIR_SOURCE)?,
        dir_port: parse(values, DIR_SOURCE)?,
        or_port: parse(values, DIR_SOURCE)?,
    })
}

fn legacy_dir_source<'a>(item: &Item<'a>) -> Result<DirSource<'a>, ParseError> {
    let mut values = item.args();
    let raw = next(&mut values, DIR_SOURCE)?;
    let source = dir_source_rest(&mut values, raw)?;
    no_object(item, DIR_SOURCE)?;
    match raw.strip_suffix(LEGACY_SUFFIX) {
        Some(real) if valid_nickname(real) => Ok(source),
        _ => Err(ParseError::InvalidArgument(DIR_SOURCE)),
    }
}

fn authority_entry<'a>(
    lexer: &mut Lexer<'a>,
    intro: &Item<'a>,
) -> Result<Authority<'a>, ParseError> {
    let mut values = intro.args();
    let nickname = next(&mut values, DIR_SOURCE)?;
    if !valid_nickname(nickname) {
        return Err(ParseError::InvalidArgument(DIR_SOURCE));
    }
    let source = dir_source_rest(&mut values, nickname)?;
    no_object(intro, DIR_SOURCE)?;
    let mut contact = None;
    let mut vote_digest = None;
    // Bound: each pass consumes one item of the input, which is finite.
    while let Some(keyword) = lexer.peek_keyword()? {
        if is_section_stop(keyword) {
            break;
        }
        let item = next_item(lexer)?;
        let mut values = item.args();
        match item.keyword {
            "contact" => {
                no_object(&item, "contact")?;
                once(&mut contact, values.remaining().trim_start(), "contact")?;
            }
            "vote-digest" => {
                no_object(&item, "vote-digest")?;
                let digest = next(&mut values, "vote-digest")?;
                if !args::is_hex_bytes(digest) {
                    return Err(ParseError::InvalidArgument("vote-digest"));
                }
                once(&mut vote_digest, digest, "vote-digest")?;
            }
            _ => {}
        }
    }
    Ok(Authority {
        source,
        contact: required(contact, "contact")?,
        vote_digest: required(vote_digest, "vote-digest")?,
    })
}

pub(crate) fn valid_nickname(nickname: &str) -> bool {
    (1..=NICKNAME_LEN_MAX).contains(&nickname.len())
        && nickname.bytes().all(|byte| byte.is_ascii_alphanumeric())
}

fn valid_hostname(hostname: &str) -> bool {
    const HOSTNAME_LEN_MAX: usize = 253;
    const LABEL_LEN_MAX: usize = 63;
    let chars_ok = hostname
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'.');
    let labels_ok = hostname.split('.').all(|label| {
        !label.is_empty()
            && label.len() <= LABEL_LEN_MAX
            && !label.starts_with('-')
            && !label.ends_with('-')
    });
    let numeric = hostname
        .bytes()
        .all(|byte| byte.is_ascii_digit() || byte == b'.');
    chars_ok && labels_ok && !hostname.is_empty() && hostname.len() <= HOSTNAME_LEN_MAX && !numeric
}

fn routers<'a>(lexer: &mut Lexer<'a>) -> Result<Vec<RouterStatus<'a>>, ParseError> {
    let mut relays: Vec<RouterStatus<'a>> = Vec::new();
    relays.reserve_exact(router_lines(lexer.rest()));
    let mut valid = ValidProtocols { seen: Vec::new() };
    valid.seen.reserve_exact(VALID_PROTOCOLS_LEN_MAX);
    // Bound: RELAYS_MAX entries, then a typed error.
    while lexer.peek_keyword()? == Some(ROUTER) {
        if relays.len() >= RELAYS_MAX {
            return Err(ParseError::TooMany(ROUTER));
        }
        let relay = router_status(lexer, &mut valid)?;
        if relays
            .last()
            .is_some_and(|last| last.rsa_identity >= relay.rsa_identity)
        {
            return Err(ParseError::RelaysOutOfOrder);
        }
        relays.push(relay);
    }
    Ok(relays)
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
    weight: Option<BTreeMap<&'a str, u32>>,
}

struct ValidProtocols<'a> {
    seen: Vec<&'a str>,
}

impl<'a> ValidProtocols<'a> {
    fn check(&mut self, text: &'a str) -> Result<(), ParseError> {
        if self.seen.contains(&text) {
            return Ok(());
        }
        protocols(text, Strictness::TorCompatible, "pr")?;
        if self.seen.len() < VALID_PROTOCOLS_LEN_MAX {
            self.seen.push(text);
        }
        Ok(())
    }
}

fn router_status<'a>(
    lexer: &mut Lexer<'a>,
    valid: &mut ValidProtocols<'a>,
) -> Result<RouterStatus<'a>, ParseError> {
    let intro = next_item(lexer)?;
    let mut values = intro.args();
    let nickname = next(&mut values, ROUTER)?;
    if !valid_nickname(nickname) {
        return Err(ParseError::InvalidArgument(ROUTER));
    }
    let rsa_identity =
        b64_fixed(next(&mut values, ROUTER)?).ok_or(ParseError::InvalidArgument(ROUTER))?;
    next(&mut values, ROUTER)?;
    next(&mut values, ROUTER)?;
    let ipv4 = parse(&mut values, ROUTER)?;
    let or_port = parse(&mut values, ROUTER)?;
    let dir_port = parse(&mut values, ROUTER)?;
    no_object(&intro, ROUTER)?;
    let mut items = RouterItems::default();
    // Bound: each pass consumes one item of the input, which is finite.
    while let Some(keyword) = lexer.peek_keyword()? {
        if is_section_stop(keyword) {
            break;
        }
        items.item(&next_item(lexer)?, valid)?;
    }
    Ok(RouterStatus {
        nickname,
        rsa_identity,
        ipv4,
        or_port,
        dir_port,
        addresses: items.addresses,
        flags: required(items.flags, "s")?,
        version: items.version,
        weight: weight(items.weight.as_ref())?,
        md_digest: required(items.md_digest, "m")?,
        protocols: required(items.protocols, "pr")?,
    })
}

impl<'a> RouterItems<'a> {
    fn item(&mut self, item: &Item<'a>, valid: &mut ValidProtocols<'a>) -> Result<(), ParseError> {
        let mut values = item.args();
        match item.keyword {
            "m" => {
                let digest = b64_fixed(next(&mut values, "m")?);
                once(
                    &mut self.md_digest,
                    digest.ok_or(ParseError::InvalidArgument("m"))?,
                    "m",
                )?;
            }
            "a" => {
                if self.addresses.len() >= ADDRESSES_MAX {
                    return Err(ParseError::TooMany("a"));
                }
                self.addresses.push(parse(&mut values, "a")?);
            }
            "s" => {
                let implicit = flags::RUNNING | flags::VALID;
                once(&mut self.flags, flag_bits(&mut values, implicit, "s")?, "s")?;
            }
            "v" => once(&mut self.version, values.remaining(), "v")?,
            "pr" => {
                let text = values.remaining();
                valid.check(text)?;
                once(&mut self.protocols, text, "pr")?;
            }
            "w" => {
                let params = args::param_values(values.remaining(), "w")?;
                once(&mut self.weight, params, "w")?;
            }
            "p" | "id" | "stats" => {}
            _ => return Ok(()),
        }
        no_object(item, "router status")
    }
}

fn weight(params: Option<&BTreeMap<&str, u32>>) -> Result<Weight, ParseError> {
    let Some(params) = params else {
        return Ok(Weight::Unmeasured(0));
    };
    let Some(bandwidth) = params.get("Bandwidth").copied() else {
        return Ok(Weight::Unmeasured(0));
    };
    match params.get("Unmeasured") {
        None | Some(0) => Ok(Weight::Measured(bandwidth)),
        Some(1) => Ok(Weight::Unmeasured(bandwidth)),
        Some(_) => Err(ParseError::InvalidArgument("w")),
    }
}

fn footer<'a>(lexer: &mut Lexer<'a>) -> Result<Params<'a>, ParseError> {
    let mut found: Option<Params<'a>> = None;
    // Bound: a second footer is refused, so this runs at most twice.
    while lexer.peek_keyword()? == Some(FOOTER) {
        if found.is_some() {
            return Err(ParseError::RepeatedItem(FOOTER));
        }
        no_object(&next_item(lexer)?, FOOTER)?;
        let mut weights = None;
        // Bound: each pass consumes one item of the input, which is finite.
        while let Some(keyword) = lexer.peek_keyword()? {
            if is_section_stop(keyword) {
                break;
            }
            let item = next_item(lexer)?;
            if item.keyword == "bandwidth-weights" {
                no_object(&item, "bandwidth-weights")?;
                let params = Params::parse(item.args().remaining(), "bandwidth-weights")?;
                once(&mut weights, params, "bandwidth-weights")?;
            }
        }
        found = Some(weights.unwrap_or_default());
    }
    found.ok_or(ParseError::MissingItem(FOOTER))
}

fn signatures<'a>(lexer: &mut Lexer<'a>) -> Result<Vec<Signature<'a>>, ParseError> {
    let mut found = Vec::new();
    // Bound: each pass consumes one item of the input, which is finite;
    // SIGNATURES_MAX signatures, then a typed error.
    while let Some(keyword) = lexer.peek_keyword()? {
        if keyword == INTRO {
            break;
        }
        let item = next_item(lexer)?;
        if item.keyword == SIGNATURE {
            if found.len() >= SIGNATURES_MAX {
                return Err(ParseError::TooMany(SIGNATURE));
            }
            found.push(signature(&item)?);
        }
    }
    Ok(found)
}

fn signature<'a>(item: &Item<'a>) -> Result<Signature<'a>, ParseError> {
    let mut values = item.args();
    let looks_like_fingerprint = values
        .clone()
        .next_arg()
        .is_some_and(|arg| arg.bytes().all(|byte| byte.is_ascii_hexdigit()));
    let algorithm = if looks_like_fingerprint {
        DigestAlgorithm::Sha1
    } else {
        match next(&mut values, SIGNATURE)? {
            "sha1" => DigestAlgorithm::Sha1,
            "sha256" => DigestAlgorithm::Sha256,
            other => DigestAlgorithm::Unknown(other),
        }
    };
    let identity =
        fingerprint(next(&mut values, SIGNATURE)?).ok_or(ParseError::InvalidArgument(SIGNATURE))?;
    let signing_key_digest =
        fingerprint(next(&mut values, SIGNATURE)?).ok_or(ParseError::InvalidArgument(SIGNATURE))?;
    let data = object(item, SIGNATURE, &[SIGNATURE_LABEL])?;
    if args::object_bytes(data, &mut []).is_none() {
        return Err(ParseError::ObjectData(SIGNATURE));
    }
    Ok(Signature {
        algorithm,
        identity,
        signing_key_digest,
        data,
        keyword_and_separator: item.keyword_and_separator(),
    })
}
