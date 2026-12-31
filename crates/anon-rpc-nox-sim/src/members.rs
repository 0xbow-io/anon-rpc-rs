use std::fmt::Write as _;

use anon_rpc_nox::abi::{self, Profile, WORD};
use anon_rpc_nox::claim::push_hex;
use anon_rpc_nox::directory::{Pinned, PinnedMember};
use anon_rpc_nox::json;
use anon_rpc_nox::rng::Drbg;
use anon_rpc_nox::topology::{
    LAYER_ENTRY, LAYER_EXIT, LAYER_MIX, ROLE_EXIT, ROLE_RELAY, address_text, fingerprint,
    primary_layer,
};

pub const CHAIN_ID: u64 = 421_614;
pub const REGISTRY: [u8; 20] = [0xf7; 20];
pub const ENTRIES: usize = 3;
pub const MIXES: usize = 4;
pub const EXITS: usize = 3;

#[derive(Clone, Debug)]
pub struct Member {
    pub address: [u8; 20],
    pub secret: [u8; 32],
    pub key: [u8; 32],
    pub url: String,
    pub ingress: String,
    pub layer: u8,
    pub role: u8,
    pub online: bool,
    pub frozen: bool,
}

pub fn member(rng: &mut Drbg, index: usize, layer: u8) -> Member {
    let role = if layer == LAYER_EXIT {
        ROLE_EXIT
    } else {
        ROLE_RELAY
    };
    let address = loop {
        let address: [u8; 20] = rng.array();
        if primary_layer(&address, role) == layer {
            break address;
        }
    };
    let secret: [u8; 32] = rng.array();
    let mut peer = String::new();
    for byte in rng.array::<24>() {
        let alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
        peer.push(char::from(alphabet[usize::from(byte) % alphabet.len()]));
    }
    Member {
        address,
        secret,
        key: x25519::x25519_base(&secret),
        url: format!("/ip4/198.51.100.{index}/tcp/15000/p2p/12D3KooW{peer}"),
        ingress: format!("https://nox-{index}.sim.test"),
        layer,
        role,
        online: true,
        frozen: false,
    }
}

pub fn members(rng: &mut Drbg) -> Vec<Member> {
    let mut out = Vec::new();
    let layers = [
        (LAYER_ENTRY, ENTRIES),
        (LAYER_MIX, MIXES),
        (LAYER_EXIT, EXITS),
    ];
    for (layer, count) in layers {
        for _ in 0..count {
            let index = out.len() + 1;
            out.push(member(rng, index, layer));
        }
    }
    out.sort_by_key(|member| member.address);
    out
}

pub fn rekey(member: &mut Member, rng: &mut Drbg) {
    member.secret = rng.array();
    member.key = x25519::x25519_base(&member.secret);
}

pub fn host_of(url: &str) -> &str {
    url.strip_prefix("https://").unwrap_or(url)
}

fn hex(bytes: &[u8]) -> String {
    let mut out = Vec::new();
    push_hex(&mut out, bytes);
    String::from_utf8(out).unwrap_or_default()
}

#[derive(Clone, Copy, Debug, Default)]
pub struct SeedLies {
    pub key_of: Option<usize>,
    pub stale_by_s: u64,
    pub future_by_s: u64,
    pub pow_difficulty: Option<u32>,
}

pub fn seed_json(members: &[Member], block: u64, now_s: u64, lies: SeedLies) -> Vec<u8> {
    let mut nodes = Vec::new();
    let mut liveness = Vec::new();
    for (at, member) in members.iter().enumerate() {
        let mut key = member.key;
        if lies.key_of == Some(at) {
            key[0] ^= 1;
        }
        let address = address_text(&member.address);
        nodes.push(format!(
            "{{\"address\":\"{address}\",\"frozen\":{},\"ingress_url\":\"{}\",\"is_privileged\":true,\"last_seen\":{now_s},\"layer\":{},\"metadata_url\":\"\",\"role\":{},\"sphinx_key\":\"{}\",\"stake\":\"0\",\"url\":\"{}\"}}",
            member.frozen,
            member.ingress,
            member.layer,
            member.role,
            hex(&key),
            member.url
        ));
        let status = if member.online { "online" } else { "offline" };
        let observed = now_s + lies.future_by_s;
        liveness.push(format!(
            "{{\"address\":\"{address}\",\"build_version\":\"sim\",\"capabilities\":[\"surb_v2\",\"tunnel_v1\"],\"observed_at_unix\":{observed},\"status\":\"{status}\"}}"
        ));
    }
    let print = fingerprint(members.iter().map(|member| &member.address));
    let stamp = now_s.saturating_sub(lies.stale_by_s) + lies.future_by_s;
    let work = lies.pow_difficulty.unwrap_or(1);
    format!(
        "{{\"block_number\":{block},\"fingerprint\":\"{}\",\"liveness\":[{}],\"nodes\":[{}],\"pow_difficulty\":{work},\"schema_version\":2,\"timestamp\":{stamp}}}",
        hex(&print),
        liveness.join(","),
        nodes.join(",")
    )
    .into_bytes()
}

pub fn pinned(members: &[Member], block: u64) -> Pinned {
    let list: Vec<PinnedMember> = members
        .iter()
        .map(|member| PinnedMember {
            address: member.address,
            sphinx_key: member.key,
            url: Box::leak(member.url.clone().into_boxed_str()),
            ingress_url: Box::leak(member.ingress.clone().into_boxed_str()),
            metadata_url: "",
            role: member.role,
        })
        .collect();
    Pinned {
        chain_id: CHAIN_ID,
        block,
        registry: REGISTRY,
        members: Box::leak(list.into_boxed_slice()),
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct ProviderLies {
    pub down: bool,
    pub key_of: Option<usize>,
    pub count_off: bool,
}

fn profile(member: &Member, lies: ProviderLies, at: usize) -> Profile {
    let mut key = member.key;
    if lies.key_of == Some(at) {
        key[0] ^= 1;
    }
    Profile {
        sphinx_key: key,
        url: member.url.clone(),
        ingress_url: member.ingress.clone(),
        metadata_url: String::new(),
        stake: [0; WORD],
        registered: true,
        status: 1,
        frozen: member.frozen,
    }
}

fn word_hex(value: u64) -> String {
    let mut out = Vec::new();
    abi::push_u64(&mut out, value);
    hex(&out)
}

fn address_from_call(data: &str) -> Option<[u8; 20]> {
    let hex = data.strip_prefix("0x")?;
    anon_rpc_nox::claim::decode_hex(hex.as_bytes().get(8 + 24..8 + 64)?)
}

pub fn provider_answer(
    members: &[Member],
    head: u64,
    body: &[u8],
    lies: ProviderLies,
) -> Option<Vec<u8>> {
    if lies.down {
        return None;
    }
    let doc = json::parse(body).ok()?;
    let mut items = Vec::new();
    for call in doc.root().children() {
        let id = call.get("id")?.u64()?;
        let result = answer_call(members, head, call, lies)?;
        items.push(format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"result\":\"0x{result}\"}}"
        ));
    }
    Some(format!("[{}]", items.join(",")).into_bytes())
}

fn answer_call(
    members: &[Member],
    head: u64,
    call: json::Value<'_, '_>,
    lies: ProviderLies,
) -> Option<String> {
    if call.get("method")?.str()? == "eth_blockNumber" {
        return Some(format!("{head:x}"));
    }
    let params = call.get("params")?;
    let data = params.children().next()?.get("data")?.str()?;
    let selector = data.get(2..10)?;
    let named = |signature: &str| hex(&abi::selector(signature)) == selector;
    if named(abi::FINGERPRINT) {
        return Some(hex(&fingerprint(
            members.iter().map(|member| &member.address),
        )));
    }
    if named(abi::RELAYER_COUNT) {
        let count = members.len() as u64 + u64::from(lies.count_off);
        return Some(word_hex(count));
    }
    let address = address_from_call(&data)?;
    let at = members
        .iter()
        .position(|member| member.address == address)?;
    let member = members.get(at)?;
    if named(abi::NODE_ROLE) {
        return Some(word_hex(u64::from(member.role)));
    }
    if named(abi::RELAYERS) {
        return Some(hex(&abi::encode_profile(&profile(member, lies, at))));
    }
    None
}

pub fn describe(members: &[Member]) -> String {
    let mut out = String::new();
    for member in members {
        let _ = write!(
            out,
            "{}:{} ",
            member.layer,
            &address_text(&member.address)[..8]
        );
    }
    out
}
