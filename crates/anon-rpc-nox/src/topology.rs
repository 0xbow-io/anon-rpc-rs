use alloc::string::String;
use alloc::vec::Vec;

use crate::abi::{self, ADDRESS_LEN, Profile, WORD};
use crate::claim::decode_hex;
use crate::json::{self, Value};
use crate::kind::{Error, Kind};
use crate::primitives::{keccak256, sha256_public};

pub const SCHEMA_VERSION: u64 = 2;
pub const MEMBERS_MAX: usize = 64;
pub const TUNNEL_CAPABILITY: &str = "tunnel_v1";
pub const LAYER_ENTRY: u8 = 0;
pub const LAYER_MIX: u8 = 1;
pub const LAYER_EXIT: u8 = 2;
pub const ROLE_RELAY: u8 = 1;
pub const ROLE_EXIT: u8 = 2;
pub const ROLE_FULL: u8 = 3;
pub const URL_MAX: usize = 256;

const UNTRUSTED: Kind = Kind::DirectoryUntrusted;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub address: [u8; ADDRESS_LEN],
    pub sphinx_key: [u8; WORD],
    pub url: String,
    pub ingress_url: String,
    pub metadata_url: String,
    pub stake: String,
    pub privileged: bool,
    pub layer: u8,
    pub role: u8,
    pub online: bool,
    pub observed_at: u64,
    pub tunnel: bool,
}

impl Member {
    pub fn ingress_host(&self) -> Option<&str> {
        https_host(&self.ingress_url)
    }
}

pub fn https_host(url: &str) -> Option<&str> {
    let rest = url.strip_prefix("https://")?;
    let host = rest.strip_suffix('/').unwrap_or(rest);
    let valid = !host.is_empty()
        && host.len() <= 253
        && host
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'.');
    valid.then_some(host)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seed {
    pub block_number: u64,
    pub timestamp: u64,
    pub fingerprint: [u8; WORD],
    pub pow_difficulty: u32,
    pub members: Vec<Member>,
}

fn untrusted(detail: &'static str) -> Error {
    Error::new(UNTRUSTED, detail)
}

pub fn address_text(address: &[u8; ADDRESS_LEN]) -> String {
    let mut out = Vec::new();
    out.extend_from_slice(b"0x");
    crate::claim::push_hex(&mut out, address);
    String::from_utf8(out).unwrap_or_default()
}

fn parse_address(text: &str) -> Option<[u8; ADDRESS_LEN]> {
    let hex = text.strip_prefix("0x")?;
    if hex.bytes().any(|byte| byte.is_ascii_uppercase()) {
        return None;
    }
    decode_hex(hex.as_bytes())
}

pub fn primary_layer(address: &[u8; ADDRESS_LEN], role: u8) -> u8 {
    let hash = sha256_public(&[address_text(address).as_bytes()]);
    match role {
        ROLE_RELAY => hash[0] % 2,
        ROLE_EXIT => LAYER_EXIT,
        _ => hash[0] % 3,
    }
}

pub fn fingerprint<'a>(addresses: impl Iterator<Item = &'a [u8; ADDRESS_LEN]>) -> [u8; WORD] {
    let mut out = [0u8; WORD];
    for address in addresses {
        let hash = keccak256(address);
        for (o, h) in out.iter_mut().zip(hash) {
            *o ^= h;
        }
    }
    out
}

fn text_field(node: Value<'_, '_>, key: &str, optional: bool) -> Result<String, Error> {
    match node.get(key) {
        None if optional => Ok(String::new()),
        None => Err(untrusted("a seed member lacks a field")),
        Some(value) => {
            let text = value.str().ok_or(untrusted("a seed field is not text"))?;
            if text.len() > URL_MAX {
                return Err(untrusted("a seed field is too long"));
            }
            Ok(text)
        }
    }
}

fn small(node: Value<'_, '_>, key: &str) -> Result<u8, Error> {
    let value = node.get(key).and_then(|value| value.u64());
    value
        .and_then(|value| u8::try_from(value).ok())
        .ok_or(untrusted("a seed member has a bad role or layer"))
}

fn member(node: Value<'_, '_>) -> Result<Member, Error> {
    let address = text_field(node, "address", false)?;
    let address = parse_address(&address).ok_or(untrusted("a seed address is not normalized"))?;
    let key = text_field(node, "sphinx_key", false)?;
    let sphinx_key = decode_hex(key.as_bytes()).ok_or(untrusted("a seed Sphinx key is bad"))?;
    let stake = text_field(node, "stake", false)?;
    let canonical = !stake.is_empty()
        && stake.bytes().all(|byte| byte.is_ascii_digit())
        && (stake == "0" || !stake.starts_with('0'));
    if !canonical {
        return Err(untrusted("a seed stake is not a decimal"));
    }
    let privileged = node
        .get("is_privileged")
        .and_then(|value| value.bool())
        .ok_or(untrusted("a seed member lacks is_privileged"))?;
    Ok(Member {
        address,
        sphinx_key,
        url: text_field(node, "url", false)?,
        ingress_url: text_field(node, "ingress_url", true)?,
        metadata_url: text_field(node, "metadata_url", true)?,
        stake,
        privileged,
        layer: small(node, "layer")?,
        role: small(node, "role")?,
        online: false,
        observed_at: 0,
        tunnel: false,
    })
}

fn check_member(member: &Member, previous: Option<&Member>) -> Result<(), Error> {
    if previous.is_some_and(|previous| previous.address >= member.address) {
        return Err(untrusted("seed addresses are not in canonical order"));
    }
    if !matches!(member.role, ROLE_RELAY..=ROLE_FULL) {
        return Err(untrusted("a seed member has an unknown role"));
    }
    if member.layer != primary_layer(&member.address, member.role) {
        return Err(untrusted("a seed layer is not canonical for its role"));
    }
    Ok(())
}

fn liveness(member: &mut Member, record: Value<'_, '_>) -> Result<(), Error> {
    let address = text_field(record, "address", false)?;
    if parse_address(&address) != Some(member.address) {
        return Err(untrusted("seed liveness does not follow the members"));
    }
    let status = text_field(record, "status", false)?;
    member.online = status == "online";
    member.observed_at = record
        .get("observed_at_unix")
        .and_then(|value| value.u64())
        .ok_or(untrusted("seed liveness lacks a time"))?;
    member.tunnel = record.get("capabilities").is_some_and(|list| {
        list.children()
            .take(MEMBERS_MAX)
            .any(|item| item.str().as_deref() == Some(TUNNEL_CAPABILITY))
    });
    Ok(())
}

pub fn parse_seed(body: &[u8]) -> Result<Seed, Error> {
    let doc = json::parse(body).map_err(|_| untrusted("the seed answer is not JSON"))?;
    let root = doc.root();
    let number = |key: &str| root.get(key).and_then(|value| value.u64());
    if number("schema_version") != Some(SCHEMA_VERSION) {
        return Err(untrusted("the seed answer is not schema 2"));
    }
    let block_number = number("block_number")
        .filter(|block| *block > 0)
        .ok_or(untrusted("the seed answer has no block"))?;
    let fingerprint = root
        .get("fingerprint")
        .and_then(|value| value.str())
        .and_then(|text| decode_hex(text.as_bytes()))
        .ok_or(untrusted("the seed fingerprint is bad"))?;
    let pow_difficulty = number("pow_difficulty")
        .and_then(|value| u32::try_from(value).ok())
        .ok_or(untrusted("the seed has no proof-of-work difficulty"))?;
    let members = members(root)?;
    let seed = Seed {
        block_number,
        timestamp: number("timestamp").unwrap_or(0),
        fingerprint,
        pow_difficulty,
        members,
    };
    if fingerprint_of(&seed.members) != seed.fingerprint {
        return Err(untrusted("the seed fingerprint does not match its members"));
    }
    Ok(seed)
}

fn members(root: Value<'_, '_>) -> Result<Vec<Member>, Error> {
    let nodes = root
        .get("nodes")
        .ok_or(untrusted("the seed has no nodes"))?;
    let records = root
        .get("liveness")
        .ok_or(untrusted("the seed has no liveness"))?;
    let mut members: Vec<Member> = Vec::new();
    let mut records = records.children();
    for node in nodes.children() {
        if members.len() >= MEMBERS_MAX {
            return Err(untrusted("the seed lists too many members"));
        }
        let mut next = member(node)?;
        check_member(&next, members.last())?;
        let record = records.next().ok_or(untrusted("seed liveness is short"))?;
        liveness(&mut next, record)?;
        members.push(next);
    }
    if records.next().is_some() {
        return Err(untrusted("seed liveness is long"));
    }
    if members.is_empty() {
        return Err(untrusted("the seed lists no members"));
    }
    Ok(members)
}

pub fn fingerprint_of(members: &[Member]) -> [u8; WORD] {
    fingerprint(members.iter().map(|member| &member.address))
}

pub fn matches_profile(member: &Member, profile: &Profile, role: u8) -> bool {
    let stake_zero = abi::is_zero(&profile.stake);
    member.sphinx_key == profile.sphinx_key
        && member.url == profile.url
        && member.ingress_url == profile.ingress_url
        && member.metadata_url == profile.metadata_url
        && member.stake == abi::decimal_u256(&profile.stake)
        && member.privileged == stake_zero
        && profile.registered
        && matches!(profile.status, 1 | 2)
        && member.role == role
}
