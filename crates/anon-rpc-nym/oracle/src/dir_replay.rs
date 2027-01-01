use std::collections::BTreeMap;
use std::io::Read;
use std::path::Path;

use crate::nymdir::config::{Contract, MAINNET, Network, Signer};
use crate::nymdir::directory::Directory;
use crate::nymdir::error::{DirError, ProvenKey};
use crate::nymdir::refresh::{Fetch, Next, Quorum, Request, Response};
use crate::nymdir::snapshot::{Signed, Snapshot, parse_signed, signing_payload};
use crate::nymdir::{abci, cache, sim};

pub const ROUNDS_MAX: usize = 64;

pub struct Capture {
    pub dir: std::path::PathBuf,
    pub files: BTreeMap<String, Vec<u8>>,
}

impl Capture {
    pub fn load(dir: &Path) -> Self {
        let mut files = BTreeMap::new();
        for entry in std::fs::read_dir(dir).expect("capture directory") {
            let path = entry.expect("entry").path();
            let Some(name) = path
                .file_name()
                .and_then(|n| n.to_str())
                .and_then(|n| n.strip_suffix(".gz"))
            else {
                continue;
            };
            let raw = std::fs::read(&path).expect("capture file");
            let mut body = Vec::new();
            flate2::read::GzDecoder::new(raw.as_slice())
                .read_to_end(&mut body)
                .expect("gzip");
            files.insert(name.to_owned(), body);
        }
        Self {
            dir: dir.to_path_buf(),
            files,
        }
    }

    pub fn get(&self, name: &str) -> &[u8] {
        self.files.get(name).map_or(&[], Vec::as_slice)
    }
}

const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

pub fn base58(bytes: &[u8]) -> String {
    let mut digits: Vec<u8> = Vec::new();
    for &byte in bytes {
        let mut carry = u32::from(byte);
        for digit in &mut digits {
            carry += u32::from(*digit) << 8;
            *digit = (carry % 58) as u8;
            carry /= 58;
        }
        while carry > 0 {
            digits.push((carry % 58) as u8);
            carry /= 58;
        }
    }
    let zeros = bytes.iter().take_while(|&&b| b == 0).count();
    let mut out = "1".repeat(zeros);
    out.extend(
        digits
            .iter()
            .rev()
            .map(|&d| char::from(ALPHABET[usize::from(d)])),
    );
    out
}

fn hex(bytes: &[u8], upper: bool) -> String {
    bytes
        .iter()
        .map(|b| {
            if upper {
                format!("{b:02X}")
            } else {
                format!("{b:02x}")
            }
        })
        .collect()
}

fn b64(bytes: &[u8]) -> String {
    ct_base64::encode(bytes, ct_base64::Alphabet::Standard)
}

pub fn seeds() -> [[u8; 32]; 3] {
    [[11; 32], [22; 32], [33; 32]]
}

pub fn test_network() -> &'static Network {
    let keys = seeds().map(|seed| *ed25519::SigningKey::from_seed(&seed).public_key());
    let bases = [
        "https://signer-0.test/api",
        "https://signer-1.test/api",
        "https://signer-2.test/api",
    ];
    let signers = [0, 1, 2].map(|i| Signer {
        api_base: bases[i],
        serves_gzip: i == 2,
        key: keys[i],
    });
    let contract = |c: &Contract| Contract {
        address: c.address,
        raw: c.raw,
        part: c.part,
    };
    Box::leak(Box::new(Network {
        chain_id: MAINNET.chain_id,
        signers,
        rpc_base: "https://rpc.test",
        directory: contract(&MAINNET.directory),
        performance: contract(&MAINNET.performance),
        mixnet: contract(&MAINNET.mixnet),
    }))
}

pub fn signed_body(
    network: &Network,
    contract: &Contract,
    snapshot: &Snapshot,
    signer: usize,
    forge: bool,
) -> Vec<u8> {
    let key = ed25519::SigningKey::from_seed(&seeds()[signer]);
    let mut signature = key
        .sign(&signing_payload(snapshot, network, contract))
        .expect("sign");
    if forge {
        signature[0] ^= 1;
    }
    format!(
        r#"{{"snapshot":{{"chain_id":"{}","contract":"{}","height":"{}","app_hash":"{}","accumulator":"{}","node_identities_hash":"{}"}},"signer":"{}","signature":"{}"}}"#,
        network.chain_id,
        contract.address,
        snapshot.height,
        hex(&snapshot.app_hash, true),
        b64(snapshot.accumulator.as_slice()),
        hex(&snapshot.node_identities_hash, false),
        base58(key.public_key()),
        base58(&signature),
    )
    .into_bytes()
}

pub fn captured(capture: &Capture, name: &str, contract: &Contract) -> Signed {
    parse_signed(capture.get(name), &MAINNET, contract).expect("captured snapshot")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    Honest,
    OneSignerLies,
    LiarAndSilent,
    SignersSplit,
    TwoSilent,
    TwoLieTogether,
    ForgedPair,
    HeightsSpread,
    RecordDroppedOneSource,
    RecordDropped,
    RecordChanged,
    RecordReplayed,
    IdentityChanged,
    KeyWithdrawn,
    FewerPages,
    ScoreChanged,
    RolesOtherHeight,
    ProofHeightLabel,
    OlderThanHeld,
    ClockBehind,
    Expired,
}

const FEWER_ROWS: usize = 4_200;

pub const CASES: [Case; 21] = [
    Case::Honest,
    Case::OneSignerLies,
    Case::LiarAndSilent,
    Case::SignersSplit,
    Case::TwoSilent,
    Case::TwoLieTogether,
    Case::ForgedPair,
    Case::HeightsSpread,
    Case::RecordDroppedOneSource,
    Case::RecordDropped,
    Case::RecordChanged,
    Case::RecordReplayed,
    Case::IdentityChanged,
    Case::KeyWithdrawn,
    Case::FewerPages,
    Case::ScoreChanged,
    Case::RolesOtherHeight,
    Case::ProofHeightLabel,
    Case::OlderThanHeld,
    Case::ClockBehind,
    Case::Expired,
];

pub fn expected(case: Case, role: u8) -> Result<(), DirError> {
    use crate::nymdir::error::Part;
    use crate::nymdir::ics23::ProofFault;
    match case {
        Case::Honest
        | Case::OneSignerLies
        | Case::HeightsSpread
        | Case::RecordDroppedOneSource
        | Case::KeyWithdrawn
        | Case::FewerPages => Ok(()),
        Case::LiarAndSilent | Case::SignersSplit => Err(DirError::SignersDisagree),
        Case::TwoSilent => Err(DirError::SignersSilent),
        Case::TwoLieTogether | Case::RecordDropped | Case::RecordChanged | Case::RecordReplayed => {
            Err(DirError::Accumulator(Part::Records))
        }
        Case::ForgedPair => Err(DirError::NoQuorum),
        Case::IdentityChanged => Err(DirError::NodeIdentitiesHash),
        Case::ScoreChanged => Err(DirError::Accumulator(Part::PerformanceRecords)),
        Case::RolesOtherHeight => Err(DirError::Proof {
            key: ProvenKey::Role(role),
            fault: ProofFault::RootMismatch,
        }),
        Case::ProofHeightLabel => Err(DirError::HeightMismatch(Part::Proof)),
        Case::OlderThanHeld => Err(DirError::OlderThanHeld),
        Case::ClockBehind => Err(DirError::ClockBehind),
        Case::Expired => Err(DirError::Expired),
    }
}

pub struct World {
    pub network: &'static Network,
    pub case: Case,
    pub seed: u64,
    pub directory: Snapshot,
    pub performance: Snapshot,
    pub pages: Vec<Vec<u8>>,
    pub identities: Vec<u8>,
    pub scores: Vec<Vec<u8>>,
    pub proofs: BTreeMap<String, Vec<u8>>,
    pub withdrawn: Option<u32>,
    pub role: u8,
}

fn lie(snapshot: &Snapshot, flavour: u8) -> Snapshot {
    let mut lie = snapshot.clone();
    lie.node_identities_hash[usize::from(flavour)] ^= 1;
    lie
}

impl World {
    pub fn signed_snapshot(
        &self,
        signer: usize,
        performance: bool,
        height: Option<u64>,
    ) -> Option<Vec<u8>> {
        let network = self.network;
        let (contract, honest) = if performance {
            (&network.performance, &self.performance)
        } else {
            (&network.directory, &self.directory)
        };
        let spread = |delta: u64| {
            let mut later = honest.clone();
            later.height += delta;
            later
        };
        let snapshot = match (self.case, signer, height) {
            (Case::LiarAndSilent | Case::TwoSilent, 1, _) | (Case::TwoSilent, 2, _) => return None,
            (_, _, Some(h)) if h == honest.height => honest.clone(),
            (_, _, Some(_)) => return None,
            (Case::OneSignerLies | Case::LiarAndSilent, 0, _) if !performance => lie(honest, 1),
            (Case::SignersSplit, 0 | 1, _) if !performance => {
                lie(honest, u8::try_from(signer).unwrap_or(0) + 1)
            }
            (Case::TwoLieTogether | Case::ForgedPair, 0 | 1, _) if !performance => {
                let mut lie = honest.clone();
                lie.accumulator[3] ^= 1;
                lie
            }
            (Case::HeightsSpread, 0, _) => spread(200),
            (Case::HeightsSpread, 1, _) => spread(100),
            _ => honest.clone(),
        };
        let forge = self.case == Case::ForgedPair && signer < 2 && !performance;
        Some(signed_body(network, contract, &snapshot, signer, forge))
    }
}

fn lp(buf: &mut Vec<u8>, bytes: &[u8]) {
    buf.extend_from_slice(&u32::try_from(bytes.len()).expect("short").to_le_bytes());
    buf.extend_from_slice(bytes);
}

fn unb64(text: &serde_json::Value) -> Vec<u8> {
    ct_base64::decode(
        text.as_str().expect("base64 text").as_bytes(),
        ct_base64::Alphabet::Standard,
    )
    .expect("base64")
}

pub fn oracle_leaf(row: &serde_json::Value) -> Vec<u8> {
    let mut leaf = Vec::new();
    if let Some(node) = row.get("node") {
        let entry = &node["entry"];
        leaf.push(1);
        leaf.extend_from_slice(
            &u32::try_from(node["node_id"].as_u64().expect("id"))
                .expect("u32")
                .to_be_bytes(),
        );
        lp(&mut leaf, node["label"].as_str().expect("label").as_bytes());
        lp(&mut leaf, &unb64(&entry["data"]));
        lp(&mut leaf, &unb64(&entry["signature"]));
        leaf.extend_from_slice(&entry["sequence"].as_u64().expect("sequence").to_le_bytes());
    } else {
        let curated = &row["curated"];
        leaf.push(2);
        lp(&mut leaf, curated["key"].as_str().expect("key").as_bytes());
        lp(&mut leaf, &unb64(&curated["entry"]["data"]));
    }
    leaf
}

pub fn oracle_lthash(leaves: impl Iterator<Item = Vec<u8>>) -> Box<[u8; 2048]> {
    let mut lanes = [0u16; 1024];
    let mut expanded = [0u8; 2048];
    for leaf in leaves {
        let mut hasher = blake3_upstream::Hasher::new();
        hasher.update(&leaf);
        hasher.finalize_xof().fill(&mut expanded);
        for (lane, pair) in lanes.iter_mut().zip(expanded.as_chunks::<2>().0) {
            *lane = lane.wrapping_add(u16::from_le_bytes(*pair));
        }
    }
    let mut out = Box::new([0u8; 2048]);
    for (pair, lane) in out.as_chunks_mut::<2>().0.iter_mut().zip(lanes) {
        *pair = lane.to_le_bytes();
    }
    out
}

pub fn rows_of(pages: &[Vec<u8>]) -> Vec<serde_json::Value> {
    let mut rows = Vec::new();
    for page in pages {
        let value: serde_json::Value = serde_json::from_slice(page).expect("page json");
        rows.extend(
            value["entries"]["data"]
                .as_array()
                .expect("rows")
                .iter()
                .cloned(),
        );
    }
    rows
}

pub fn paginate(height: u64, rows: &[serde_json::Value], total: usize) -> Vec<Vec<u8>> {
    let pages = total.div_ceil(500).max(1);
    (0..pages)
        .map(|page| {
            let chunk: Vec<_> = rows.iter().skip(page * 500).take(500).cloned().collect();
            let body = serde_json::json!({
                "height": height.to_string(),
                "entries": {"pagination": {"total": total, "page": page, "size": chunk.len()}, "data": chunk},
            });
            serde_json::to_vec(&body).expect("json")
        })
        .collect()
}

fn active_ids(capture: &Capture) -> Vec<u32> {
    let mut ids = Vec::new();
    for role in 0..5 {
        let value = proven_raw(capture.get(&format!("proof-role-{role}")));
        let list: Vec<u32> = serde_json::from_slice(&value).expect("role list");
        ids.extend(list);
    }
    ids
}

fn proven_raw(body: &[u8]) -> Vec<u8> {
    let value: serde_json::Value = serde_json::from_slice(body).expect("abci json");
    unb64(&value["result"]["response"]["value"])
}

fn mutate_rows(
    case: Case,
    seed: u64,
    rows: &mut Vec<serde_json::Value>,
    active: &[u32],
) -> Option<u32> {
    let pick = |len: usize| usize::try_from(seed).unwrap_or(0) % len;
    match case {
        Case::RecordDropped => {
            let at = pick(rows.len());
            rows.remove(at);
        }
        Case::RecordChanged => {
            let at = pick(rows.len());
            let row = rows[at]
                .as_object_mut()
                .expect("row")
                .values_mut()
                .next()
                .expect("record");
            let data = unb64(&row["entry"]["data"]);
            let mut changed = data.clone();
            let byte = pick(changed.len().max(1));
            if let Some(b) = changed.get_mut(byte) {
                *b ^= 0x40;
            } else {
                changed.push(1);
            }
            row["entry"]["data"] = serde_json::Value::String(b64(&changed));
        }
        Case::RecordReplayed => {
            let at = pick(rows.len());
            rows[at] = rows[(at + 1) % rows.len()].clone();
        }
        Case::KeyWithdrawn => {
            let node = active[pick(active.len())];
            rows.retain(|row| {
                !(row["node"]["node_id"] == node && row["node"]["label"] == "sphinx_key")
            });
            return Some(node);
        }
        Case::FewerPages => {
            let mut spare = rows.len().saturating_sub(FEWER_ROWS);
            rows.retain(|row| {
                let id = row["node"]["node_id"].as_u64();
                let kept = id.is_none_or(|id| active.iter().any(|node| u64::from(*node) == id));
                let drop = !kept && spare > 0;
                spare -= usize::from(drop);
                !drop
            });
        }
        _ => {}
    }
    None
}

fn changed_identities(body: &[u8], seed: u64) -> Vec<u8> {
    let mut value: serde_json::Value = serde_json::from_slice(body).expect("identities json");
    let map = value["node_identities"].as_object_mut().expect("map");
    let keys: Vec<String> = map.keys().cloned().collect();
    let at = usize::try_from(seed).unwrap_or(0) % keys.len();
    let other = map[&keys[(at + 1) % keys.len()]].clone();
    map.insert(keys[at].clone(), other);
    serde_json::to_vec(&value).expect("json")
}

fn changed_scores(body: &[u8], seed: u64) -> Vec<u8> {
    let mut value: serde_json::Value = serde_json::from_slice(body).expect("scores json");
    let rows = value["entries"]["data"].as_array_mut().expect("rows");
    let at = usize::try_from(seed).unwrap_or(0) % rows.len();
    let score = if rows[at]["score"] == "0.5" {
        "0.51"
    } else {
        "0.5"
    };
    rows[at]["score"] = serde_json::Value::String(score.to_owned());
    serde_json::to_vec(&value).expect("json")
}

fn proof_keys(network: &Network, bucket: u8) -> Vec<(String, Vec<u8>)> {
    let mut keys = vec![
        (
            "proof-active-roles".to_owned(),
            abci::wasm_key(network, ProvenKey::ActiveRoles, bucket),
        ),
        (
            "proof-roles-metadata".to_owned(),
            abci::wasm_key(network, ProvenKey::RolesMetadata, bucket),
        ),
        (
            "proof-key-rotation".to_owned(),
            abci::wasm_key(network, ProvenKey::KeyRotation, bucket),
        ),
        (
            "proof-interval".to_owned(),
            abci::wasm_key(network, ProvenKey::Interval, bucket),
        ),
    ];
    for role in 0..5u8 {
        keys.push((
            format!("proof-role-{role}"),
            abci::wasm_key(network, ProvenKey::Role(role), bucket),
        ));
    }
    keys
}

impl World {
    pub fn new(capture: &Capture, other: &Capture, case: Case, seed: u64) -> Self {
        let network = test_network();
        let mut directory = captured(capture, "snapshot-0", &MAINNET.directory).snapshot;
        let performance =
            captured(capture, "performance-snapshot-0", &MAINNET.performance).snapshot;
        let honest_pages: Vec<Vec<u8>> = (0..64)
            .map(|p| capture.get(&format!("records-{p}")).to_vec())
            .take_while(|body| !body.is_empty())
            .collect();
        let mut rows = rows_of(&honest_pages);
        let active = active_ids(capture);
        let withdrawn = mutate_rows(case, seed, &mut rows, &active);
        let total = rows.len();
        let pages = match case {
            Case::RecordDropped
            | Case::RecordChanged
            | Case::RecordReplayed
            | Case::KeyWithdrawn
            | Case::FewerPages => paginate(directory.height, &rows, total),
            _ => honest_pages,
        };
        if matches!(case, Case::KeyWithdrawn | Case::FewerPages) {
            directory.accumulator = oracle_lthash(rows.iter().map(oracle_leaf));
        }
        let mut identities = capture.get("node-identities").to_vec();
        if case == Case::IdentityChanged {
            identities = changed_identities(&identities, seed);
        }
        let mut scores: Vec<Vec<u8>> = (0..16)
            .map(|p| capture.get(&format!("performance-{p}")).to_vec())
            .take_while(|body| !body.is_empty())
            .collect();
        if case == Case::ScoreChanged {
            let at = usize::try_from(seed).unwrap_or(0) % scores.len();
            scores[at] = changed_scores(&scores[at], seed);
        }
        let role = u8::try_from(seed % 5).unwrap_or(0);
        let mut proofs = BTreeMap::new();
        for (name, key) in proof_keys(network, 1) {
            let mut body = capture.get(&name).to_vec();
            if case == Case::RolesOtherHeight && name == format!("proof-role-{role}") {
                let height = directory.height.to_string();
                let old = String::from_utf8(other.get(&name).to_vec()).expect("utf8");
                let old_height = serde_json::from_str::<serde_json::Value>(&old).expect("json")["result"]["response"]["height"]
                    .as_str()
                    .expect("height")
                    .to_owned();
                body = old
                    .replace(
                        &format!("\"height\":\"{old_height}\""),
                        &format!("\"height\":\"{height}\""),
                    )
                    .into_bytes();
            }
            proofs.insert(hex(&key, false), body);
        }
        Self {
            network,
            case,
            seed,
            directory,
            performance,
            pages,
            identities,
            scores,
            proofs,
            withdrawn,
            role,
        }
    }
}

fn query_value<'a>(url: &'a str, name: &str) -> Option<&'a str> {
    let query = url.split_once('?')?.1;
    query
        .split('&')
        .find_map(|pair| pair.strip_prefix(name)?.strip_prefix('='))
}

fn dropped_row(page: &[u8]) -> Vec<u8> {
    let mut value: serde_json::Value = serde_json::from_slice(page).expect("page json");
    value["entries"]["data"].as_array_mut().expect("rows").pop();
    serde_json::to_vec(&value).expect("json")
}

impl World {
    fn serve_signer(&self, signer: usize, path: &str, url: &str) -> Option<Vec<u8>> {
        let height = self.directory.height;
        let tail = |prefix: &str| {
            path.strip_prefix(prefix)
                .map(|rest| rest.split('?').next().unwrap_or(""))
        };
        if let Some(at) = tail("/v1/directory/snapshot/") {
            return self.signed_snapshot(signer, false, at.parse().ok());
        }
        if let Some(at) = tail("/v1/performance/snapshot/") {
            return self.signed_snapshot(signer, true, at.parse().ok());
        }
        let page = query_value(url, "page").and_then(|p| p.parse::<usize>().ok());
        if path.starts_with(&format!("/v1/directory/entries/{height}/records")) {
            let page = page?;
            let Some(body) = self.pages.get(page).cloned() else {
                return Some(self.empty_page(page));
            };
            let drop = self.case == Case::RecordDroppedOneSource && signer == 0;
            return Some(if drop { dropped_row(&body) } else { body });
        }
        if path == format!("/v1/directory/entries/{height}/node-identities") {
            return Some(self.identities.clone());
        }
        if path.starts_with(&format!(
            "/v1/performance/entries/{}/records",
            self.performance.height
        )) {
            return self.scores.get(page?).cloned();
        }
        None
    }

    fn empty_page(&self, page: usize) -> Vec<u8> {
        let first: serde_json::Value = serde_json::from_slice(&self.pages[0]).expect("page json");
        let total = &first["entries"]["pagination"]["total"];
        let body = serde_json::json!({
            "height": self.directory.height.to_string(),
            "entries": {"pagination": {"total": total, "page": page, "size": 0}, "data": []},
        });
        serde_json::to_vec(&body).expect("json")
    }

    fn serve_rpc(&self, url: &str) -> Option<Vec<u8>> {
        let key = query_value(url, "data")?.strip_prefix("0x")?;
        let height: u64 = query_value(url, "height")?.parse().ok()?;
        if height != self.directory.height {
            return None;
        }
        let body = self.proofs.get(key)?.clone();
        if self.case == Case::ProofHeightLabel {
            let text = String::from_utf8(body).ok()?;
            let label = format!("\"height\":\"{height}\"");
            return Some(
                text.replace(&label, &format!("\"height\":\"{}\"", height - 100))
                    .into_bytes(),
            );
        }
        Some(body)
    }

    pub fn serve(&self, request: &Request) -> (u16, Vec<u8>) {
        let url = request.url.as_str();
        let body = if let Some(rest) = url.strip_prefix(self.network.rpc_base) {
            rest.starts_with("/abci_query?")
                .then(|| self.serve_rpc(url))
                .flatten()
        } else {
            self.network
                .signers
                .iter()
                .enumerate()
                .find_map(|(signer, s)| {
                    let path = url.strip_prefix(s.api_base)?;
                    Some(self.serve_signer(signer, path.split('?').next().unwrap_or(""), url))
                })
                .flatten()
        };
        body.map_or((404, Vec::new()), |body| (200, body))
    }

    pub fn now_s(&self, capture: &Capture) -> u64 {
        let interval = proven_raw(capture.get("proof-interval"));
        let value: serde_json::Value = serde_json::from_slice(&interval).expect("interval");
        let start = crate::nymdir::epoch::rfc3339_utc_s(
            value["current_epoch_start"]
                .as_str()
                .expect("start")
                .as_bytes(),
        )
        .expect("rfc3339");
        match self.case {
            Case::ClockBehind => start - 3600,
            Case::Expired => start + 3 * 3600,
            _ => start + 600,
        }
    }

    pub fn held(&self) -> Option<u64> {
        (self.case == Case::OlderThanHeld).then_some(self.directory.height + 100)
    }
}

fn pump<S>(
    state: &mut S,
    first: Vec<Request>,
    world: &World,
    feed: impl Fn(&mut S, Response<'_>) -> Result<Vec<Request>, DirError>,
) -> Result<(), DirError> {
    let mut queue: std::collections::VecDeque<Request> = first.into();
    let mut served = 0usize;
    let newest_first = world.seed % 2 == 0;
    while let Some(request) = if newest_first {
        queue.pop_back()
    } else {
        queue.pop_front()
    } {
        served += 1;
        assert!(served < ROUNDS_MAX * 64, "the refresh never settles");
        let (status, body) = world.serve(&request);
        let next = feed(
            state,
            Response {
                id: request.id,
                status,
                body: &body,
            },
        )?;
        queue.extend(next);
    }
    Ok(())
}

pub fn run(world: &World, now_s: u64) -> Result<Option<Directory>, DirError> {
    let (mut quorum, requests) = Quorum::start(world.network, world.held());
    pump(&mut quorum, requests, world, Quorum::feed)?;
    let (next, requests) = quorum.finish()?;
    let Next::Fetch(mut fetch) = next else {
        return Ok(None);
    };
    pump(&mut *fetch, requests, world, Fetch::feed)?;
    fetch.finish(now_s).map(Some)
}

pub fn invariants(world: &World, directory: &Directory) -> Result<(), String> {
    let rotation = directory.clock.rotation();
    if directory.nodes.len() < 200 {
        return Err(format!("only {} nodes", directory.nodes.len()));
    }
    if let Some(node) = directory
        .nodes
        .iter()
        .find(|n| n.sphinx_key(rotation).is_none())
    {
        return Err(format!(
            "node {} has no key for rotation {rotation}",
            node.node_id
        ));
    }
    if let Some(withdrawn) = world.withdrawn
        && directory.node(withdrawn).is_some()
    {
        return Err(format!("node {withdrawn} kept without a sphinx key"));
    }
    let encoded = cache::encode(directory);
    if cache::decode(&encoded).as_ref() != Ok(directory) {
        return Err("the cache does not round-trip".to_owned());
    }
    let mut damaged = encoded.clone();
    let at = usize::try_from(world.seed).unwrap_or(0) % damaged.len();
    damaged[at] ^= 1;
    if cache::decode(&damaged).is_ok() {
        return Err(format!("a cache damaged at byte {at} loaded"));
    }
    Ok(())
}

pub fn check(
    capture: &Capture,
    other: &Capture,
    case: Case,
    seed: u64,
    canary: Option<&str>,
) -> Result<(), String> {
    sim::arm(canary);
    let world = World::new(capture, other, case, seed);
    let outcome = run(&world, world.now_s(capture));
    sim::arm(None);
    let want = expected(case, world.role);
    match (outcome, want) {
        (Ok(Some(directory)), Ok(())) => invariants(&world, &directory),
        (Ok(None), _) => Err("the held directory was kept".to_owned()),
        (Err(got), Err(want)) if got == want => Ok(()),
        (got, want) => Err(format!(
            "got {:?}, want {want:?}",
            got.map(|d| d.map(|d| d.nodes.len()))
        )),
    }
}
