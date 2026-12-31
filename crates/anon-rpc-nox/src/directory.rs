use alloc::string::String;
use alloc::vec::Vec;

use crate::abi::{self, ADDRESS_LEN, Profile, WORD};
use crate::bincode::{Reader, Writer};
use crate::claim::{decode_hex, push_decimal, push_hex};
use crate::json;
use crate::kind::{Error, Kind};
use crate::sphinx::DIFFICULTY_MAX;
use crate::topology::{Member, Seed, matches_profile};

pub const LIVENESS_MAX_S: u64 = 180;
pub const SEED_STALE_S: u64 = 900;
pub const SKEW_MAX_S: u64 = 600;
pub const FRESH_S: u64 = 150;
pub const USABLE_S: u64 = 3_600;
pub const RPC_ANSWER_MAX: usize = 512 * 1024;
pub const STORED_MAX: usize = 64 * 1024;
const STORE_MAGIC: &[u8; 8] = b"nox-dir1";
const FIXED_CALLS: u64 = 3;

#[derive(Clone, Copy, Debug)]
pub struct PinnedMember {
    pub address: [u8; ADDRESS_LEN],
    pub sphinx_key: [u8; WORD],
    pub url: &'static str,
    pub ingress_url: &'static str,
    pub metadata_url: &'static str,
    pub role: u8,
}

#[derive(Clone, Copy, Debug)]
pub struct Pinned {
    pub chain_id: u64,
    pub block: u64,
    pub registry: [u8; ADDRESS_LEN],
    pub members: &'static [PinnedMember],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct View {
    pub head: u64,
    pub fingerprint: [u8; WORD],
    pub count: u64,
    pub profiles: Vec<(Profile, u8)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub member: Member,
    pub eligible: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Directory {
    pub block: u64,
    pub verified_unix: u64,
    pub pow_difficulty: u32,
    pub nodes: Vec<Node>,
}

fn push_call(
    out: &mut Vec<u8>,
    id: u64,
    registry: &[u8; ADDRESS_LEN],
    data: &[u8],
    block: Option<u64>,
) {
    out.extend_from_slice(b"{\"jsonrpc\":\"2.0\",\"id\":");
    push_decimal(out, id);
    out.extend_from_slice(b",\"method\":\"eth_call\",\"params\":[{\"to\":\"0x");
    push_hex(out, registry);
    out.extend_from_slice(b"\",\"data\":\"0x");
    push_hex(out, data);
    out.extend_from_slice(b"\"},\"");
    match block {
        Some(block) => {
            out.extend_from_slice(b"0x");
            push_quantity(out, block);
        }
        None => out.extend_from_slice(b"latest"),
    }
    out.extend_from_slice(b"\"]}");
}

fn push_quantity(out: &mut Vec<u8>, value: u64) {
    let bytes = value.to_be_bytes();
    let mut text = Vec::new();
    push_hex(&mut text, &bytes);
    let first = text
        .iter()
        .position(|digit| *digit != b'0')
        .unwrap_or(text.len() - 1);
    out.extend_from_slice(text.get(first..).unwrap_or_default());
}

pub fn batch_body(registry: &[u8; ADDRESS_LEN], seed: &Seed) -> Vec<u8> {
    let members = seed.members.iter().map(|member| &member.address);
    batch(registry, members, Some(seed.block_number))
}

pub fn batch_body_ahead(pinned: &Pinned) -> Vec<u8> {
    let members = pinned.members.iter().map(|pin| &pin.address);
    batch(&pinned.registry, members, None)
}

fn batch<'a>(
    registry: &[u8; ADDRESS_LEN],
    members: impl Iterator<Item = &'a [u8; ADDRESS_LEN]>,
    block: Option<u64>,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(
        b"[{\"jsonrpc\":\"2.0\",\"id\":0,\"method\":\"eth_blockNumber\",\"params\":[]},",
    );
    push_call(
        &mut out,
        1,
        registry,
        &abi::call_data(abi::FINGERPRINT, None),
        block,
    );
    out.push(b',');
    push_call(
        &mut out,
        2,
        registry,
        &abi::call_data(abi::RELAYER_COUNT, None),
        block,
    );
    let mut id = FIXED_CALLS;
    for address in members {
        out.push(b',');
        let relayers = abi::call_data(abi::RELAYERS, Some(address));
        push_call(&mut out, id, registry, &relayers, block);
        out.push(b',');
        let role = abi::call_data(abi::NODE_ROLE, Some(address));
        push_call(&mut out, id + 1, registry, &role, block);
        id += 2;
    }
    out.push(b']');
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Unavailable,
    Malformed,
}

fn results(body: &[u8], calls: usize) -> Result<Vec<Vec<u8>>, Answer> {
    if body.len() > RPC_ANSWER_MAX {
        return Err(Answer::Malformed);
    }
    let doc = json::parse(body).map_err(|_| Answer::Malformed)?;
    let mut out: Vec<Option<Vec<u8>>> = Vec::new();
    out.resize(calls, None);
    for item in doc.root().children().take(calls) {
        let id = item
            .get("id")
            .and_then(|id| id.u64())
            .ok_or(Answer::Malformed)?;
        if item.get("error").is_some() {
            return Err(Answer::Unavailable);
        }
        let text = item
            .get("result")
            .and_then(|v| v.str())
            .ok_or(Answer::Malformed)?;
        let hex = text.strip_prefix("0x").ok_or(Answer::Malformed)?;
        let slot = usize::try_from(id).ok().and_then(|id| out.get_mut(id));
        let slot = slot.ok_or(Answer::Malformed)?;
        *slot = Some(hex_bytes(hex.as_bytes()).ok_or(Answer::Malformed)?);
    }
    out.into_iter()
        .map(|slot| slot.ok_or(Answer::Malformed))
        .collect()
}

fn hex_bytes(hex: &[u8]) -> Option<Vec<u8>> {
    let (pairs, odd) = hex.as_chunks::<2>();
    if !odd.is_empty() {
        return None;
    }
    pairs
        .iter()
        .map(|pair| decode_hex::<1>(pair).map(|[byte]| byte))
        .collect()
}

fn quantity(bytes: &[u8]) -> Option<u64> {
    if bytes.len() > 8 {
        return None;
    }
    let mut word = [0u8; 8];
    word.get_mut(8 - bytes.len()..)?.copy_from_slice(bytes);
    Some(u64::from_be_bytes(word))
}

fn quantity_text(body: &[u8]) -> Option<u64> {
    let doc = json::parse(body).ok()?;
    let first = doc.root().children().next()?;
    let text = first.get("result")?.str()?;
    let hex = text.strip_prefix("0x")?;
    if hex.is_empty() || hex.len() > 16 {
        return None;
    }
    hex.bytes().try_fold(0u64, |value, digit| {
        Some((value << 4) | u64::from(char::from(digit).to_digit(16)?))
    })
}

pub fn parse_view(body: &[u8], members: usize) -> Result<View, Answer> {
    let calls = usize::try_from(FIXED_CALLS).unwrap_or(3) + 2 * members;
    let results = results(body, calls)?;
    let mut items = results.iter();
    let head_raw = items.next().ok_or(Answer::Malformed)?;
    let head = quantity(head_raw)
        .or_else(|| quantity_text(body))
        .ok_or(Answer::Malformed)?;
    let fingerprint = items.next().ok_or(Answer::Malformed)?;
    let count = items.next().ok_or(Answer::Malformed)?;
    let mut view = View {
        head,
        fingerprint: abi::decode_bytes32(fingerprint).map_err(|_| Answer::Malformed)?,
        count: abi::decode_u64(count).map_err(|_| Answer::Malformed)?,
        profiles: Vec::new(),
    };
    for _ in 0..members {
        let profile = items.next().ok_or(Answer::Malformed)?;
        let role = items.next().ok_or(Answer::Malformed)?;
        let profile = abi::decode_profile(profile).map_err(|_| Answer::Malformed)?;
        let role = abi::decode_u8(role).map_err(|_| Answer::Malformed)?;
        view.profiles.push((profile, role));
    }
    Ok(view)
}

fn untrusted(detail: &'static str) -> Error {
    Error::new(Kind::DirectoryUntrusted, detail)
}

fn check_view(seed: &Seed, view: &View) -> Result<(), Error> {
    if view.fingerprint != seed.fingerprint {
        return Err(untrusted(
            "the registry fingerprint differs from the seed's",
        ));
    }
    if view.count != seed.members.len() as u64 {
        return Err(untrusted("the registry counts other members than the seed"));
    }
    if seed.block_number > view.head {
        return Err(untrusted(
            "the seed names a block the chain has not reached",
        ));
    }
    for (member, (profile, role)) in seed.members.iter().zip(&view.profiles) {
        if !matches_profile(member, profile, *role) && !sim_canary!("directory-skips-profiles") {
            return Err(untrusted("a seed member differs from its registry profile"));
        }
    }
    Ok(())
}

fn matches_pinned(seed: &Seed, pinned: &Pinned) -> bool {
    seed.members.len() == pinned.members.len()
        && seed
            .members
            .iter()
            .zip(pinned.members)
            .all(|(member, pin)| {
                member.address == pin.address
                    && member.sphinx_key == pin.sphinx_key
                    && member.url == pin.url
                    && member.ingress_url == pin.ingress_url
                    && member.metadata_url == pin.metadata_url
                    && member.role == pin.role
            })
}

pub type Outcome = Result<View, Answer>;

pub struct Times {
    pub unix_s: u64,
}

pub fn verify(
    seed: &Seed,
    views: [&Outcome; 2],
    pinned: &Pinned,
    times: &Times,
) -> Result<Directory, Error> {
    let view = match views {
        [Ok(first), Ok(second)] => {
            if first.fingerprint != second.fingerprint
                || first.count != second.count
                || first.profiles != second.profiles
            {
                return Err(untrusted("the two registry providers disagree"));
            }
            first
        }
        [Ok(only), Err(_)] | [Err(_), Ok(only)] => {
            if !matches_pinned(seed, pinned)
                && !sim_canary!("directory-one-provider-trusts-changes")
            {
                return Err(Error::new(
                    Kind::DirectoryUnavailable,
                    "a change since the pinned snapshot needs both registry providers",
                ));
            }
            only
        }
        [Err(_), Err(_)] => {
            return Err(Error::new(
                Kind::DirectoryUnavailable,
                "no registry provider answered",
            ));
        }
    };
    check_view(seed, view)?;
    directory(seed, view, times)
}

pub fn verify_ahead(
    seed: &Seed,
    views: [&Outcome; 2],
    pinned: &Pinned,
    times: &Times,
) -> Option<Directory> {
    let same = seed.members.len() == pinned.members.len()
        && seed
            .members
            .iter()
            .zip(pinned.members)
            .all(|(member, pin)| member.address == pin.address);
    if !same {
        return None;
    }
    verify(seed, views, pinned, times).ok()
}

fn directory(seed: &Seed, view: &View, times: &Times) -> Result<Directory, Error> {
    let now = times.unix_s;
    if seed.timestamp > now.saturating_add(SKEW_MAX_S) {
        return Err(Error::new(
            Kind::ClockSkew,
            "the seed snapshot is dated in the future",
        ));
    }
    if now.saturating_sub(seed.timestamp) > SEED_STALE_S && !sim_canary!("directory-accepts-stale")
    {
        return Err(Error::new(
            Kind::DirectoryStale,
            "the seed snapshot is too old",
        ));
    }
    if seed.pow_difficulty > DIFFICULTY_MAX && !sim_canary!("directory-accepts-any-work") {
        return Err(untrusted(
            "the seed asks for more proof of work than the client allows",
        ));
    }
    let nodes: Vec<Node> = seed
        .members
        .iter()
        .zip(&view.profiles)
        .map(|(member, (profile, _))| {
            let fresh = member.observed_at <= now.saturating_add(SKEW_MAX_S)
                && now.saturating_sub(member.observed_at) <= LIVENESS_MAX_S;
            Node {
                member: member.clone(),
                eligible: member.online && fresh && !profile.frozen,
            }
        })
        .collect();
    if !nodes.iter().any(|node| node.eligible) {
        return Err(Error::new(
            Kind::DirectoryStale,
            "no member is online and fresh",
        ));
    }
    Ok(Directory {
        block: seed.block_number,
        verified_unix: now,
        pow_difficulty: seed.pow_difficulty,
        nodes,
    })
}

impl Directory {
    pub fn routes_as(&self, other: &Directory) -> bool {
        self.pow_difficulty == other.pow_difficulty
            && self.nodes.len() == other.nodes.len()
            && self.nodes.iter().zip(&other.nodes).all(|(ours, theirs)| {
                let (a, b) = (&ours.member, &theirs.member);
                ours.eligible == theirs.eligible
                    && a.address == b.address
                    && a.sphinx_key == b.sphinx_key
                    && a.url == b.url
                    && a.ingress_url == b.ingress_url
                    && a.layer == b.layer
                    && a.tunnel == b.tunnel
            })
    }

    pub fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(STORE_MAGIC);
        let mut writer = Writer::raw(out);
        writer
            .u64(self.block)
            .u64(self.verified_unix)
            .u32(self.pow_difficulty)
            .len(self.nodes.len());
        for node in &self.nodes {
            let member = &node.member;
            writer
                .raw_bytes(&member.address)
                .raw_bytes(&member.sphinx_key)
                .bytes(member.url.as_bytes())
                .bytes(member.ingress_url.as_bytes())
                .u8(member.layer)
                .u8(member.role)
                .bool(member.tunnel)
                .bool(node.eligible);
        }
    }

    pub fn decode(bytes: &[u8]) -> Option<Directory> {
        if bytes.len() > STORED_MAX {
            return None;
        }
        let rest = bytes.strip_prefix(STORE_MAGIC.as_slice())?;
        let mut reader = Reader::raw(rest);
        let block = reader.u64().ok()?;
        let verified_unix = reader.u64().ok()?;
        let pow_difficulty = reader.u32().ok().filter(|work| *work <= DIFFICULTY_MAX)?;
        let count = usize::try_from(reader.u64().ok()?).ok()?;
        if count > crate::topology::MEMBERS_MAX {
            return None;
        }
        let mut nodes = Vec::new();
        for _ in 0..count {
            nodes.push(stored_node(&mut reader)?);
        }
        reader.finish().ok()?;
        Some(Directory {
            block,
            verified_unix,
            pow_difficulty,
            nodes,
        })
    }
}

fn stored_node(reader: &mut Reader<'_>) -> Option<Node> {
    let address = reader.array().ok()?;
    let sphinx_key = reader.array().ok()?;
    let url = String::from(core::str::from_utf8(reader.bytes().ok()?).ok()?);
    let ingress_url = String::from(core::str::from_utf8(reader.bytes().ok()?).ok()?);
    let member = Member {
        address,
        sphinx_key,
        url,
        ingress_url,
        metadata_url: String::new(),
        stake: String::new(),
        privileged: false,
        layer: reader.u8().ok()?,
        role: reader.u8().ok()?,
        online: true,
        observed_at: 0,
        tunnel: reader.bool().ok()?,
    };
    Some(Node {
        member,
        eligible: reader.bool().ok()?,
    })
}

pub fn seed_from_pinned(pinned: &Pinned, head: u64, now_unix: u64) -> Seed {
    let members = pinned
        .members
        .iter()
        .map(|pin| Member {
            address: pin.address,
            sphinx_key: pin.sphinx_key,
            url: String::from(pin.url),
            ingress_url: String::from(pin.ingress_url),
            metadata_url: String::from(pin.metadata_url),
            stake: String::from("0"),
            privileged: true,
            layer: crate::topology::primary_layer(&pin.address, pin.role),
            role: pin.role,
            online: true,
            observed_at: now_unix,
            tunnel: pin.role == crate::topology::ROLE_EXIT,
        })
        .collect();
    Seed {
        block_number: head,
        timestamp: now_unix,
        fingerprint: crate::topology::fingerprint(pinned.members.iter().map(|pin| &pin.address)),
        pow_difficulty: 1,
        members,
    }
}

pub fn head_of(view: &Outcome) -> Option<u64> {
    view.as_ref().ok().map(|view| view.head)
}
