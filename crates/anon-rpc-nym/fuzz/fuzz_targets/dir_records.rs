#![no_main]

use anon_rpc_nym::dir::config::MAINNET;
use anon_rpc_nym::dir::error::ProvenKey;
use anon_rpc_nym::dir::records::{self, PAGE_ROWS, RecordSet};
use anon_rpc_nym::dir::{abci, cache, snapshot};
use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use libfuzzer_sys::fuzz_target;
use serde_json::Value;

const HEIGHT: u64 = 27_266_600;

fn lp(leaf: &mut Vec<u8>, bytes: &[u8]) {
    leaf.extend_from_slice(&u32::try_from(bytes.len()).unwrap_or(u32::MAX).to_le_bytes());
    leaf.extend_from_slice(bytes);
}

fn text<'a>(value: &'a Value, key: &str) -> Option<&'a str> {
    value.as_object()?.get(key)?.as_str()
}

fn bytes(value: &Value, key: &str) -> Option<Vec<u8>> {
    STANDARD.decode(text(value, key)?).ok()
}

fn leaf(row: &Value) -> Option<Vec<u8>> {
    let row = row.as_object().filter(|row| row.len() == 1)?;
    let mut leaf = Vec::new();
    if let Some(node) = row.get("node") {
        let entry = node.get("entry")?;
        leaf.push(1);
        leaf.extend_from_slice(
            &u32::try_from(node.get("node_id")?.as_u64()?)
                .ok()?
                .to_be_bytes(),
        );
        lp(&mut leaf, text(node, "label")?.as_bytes());
        lp(&mut leaf, &bytes(entry, "data")?);
        lp(&mut leaf, &bytes(entry, "signature")?);
        leaf.extend_from_slice(&entry.get("sequence")?.as_u64()?.to_le_bytes());
    } else {
        let curated = row.get("curated")?;
        leaf.push(2);
        lp(&mut leaf, text(curated, "key")?.as_bytes());
        lp(&mut leaf, &bytes(curated.get("entry")?, "data")?);
    }
    Some(leaf)
}

fn oracle_page(page: &Value) -> Option<Box<[u8; 2048]>> {
    if text(page, "height")? != HEIGHT.to_string() {
        return None;
    }
    let entries = page.get("entries")?;
    let pagination = entries.get("pagination")?;
    let rows = entries.get("data")?.as_array()?;
    let total = pagination.get("total")?.as_u64()?;
    let size = u64::try_from(rows.len()).ok()?;
    let page_label = pagination.get("page")?.as_u64()?;
    if total > PAGE_ROWS || size != total || page_label != 0 {
        return None;
    }
    let mut lanes = [0u16; 1024];
    let mut expanded = [0u8; 2048];
    for row in rows {
        let mut hasher = blake3_upstream::Hasher::new();
        hasher.update(&leaf(row)?);
        hasher.finalize_xof().fill(&mut expanded);
        for (lane, pair) in lanes.iter_mut().zip(expanded.as_chunks::<2>().0) {
            *lane = lane.wrapping_add(u16::from_le_bytes(*pair));
        }
    }
    let mut out = Box::new([0u8; 2048]);
    for (pair, lane) in out.as_chunks_mut::<2>().0.iter_mut().zip(lanes) {
        *pair = lane.to_le_bytes();
    }
    Some(out)
}

fn ours_page(body: &[u8], accumulator: &[u8; 2048]) -> bool {
    let mut set = RecordSet::new(HEIGHT);
    set.feed_page(0, body).is_ok() && set.finish(accumulator).is_ok()
}

fn page(body: &[u8]) {
    let value: Option<Value> = serde_json::from_slice(body).ok();
    let oracle = value.as_ref().and_then(oracle_page);
    let mut probe = RecordSet::new(HEIGHT);
    if probe.feed_page(0, body).is_ok() && probe.is_complete() {
        let accumulator = oracle
            .as_ref()
            .expect("the oracle reads every page we accept");
        assert!(
            ours_page(body, accumulator),
            "our accumulator differs from the oracle's"
        );
    }
    if let (Some(value), Some(accumulator)) = (value, oracle) {
        let canonical = serde_json::to_vec(&value).expect("json");
        assert!(
            ours_page(&canonical, &accumulator),
            "we reject a canonical page the oracle reads"
        );
    }
}

fn oracle_identities(value: &Value) -> Option<Vec<(u32, [u8; 32])>> {
    if text(value, "height")? != HEIGHT.to_string() {
        return None;
    }
    let mut pairs = Vec::new();
    for (id, key) in value.get("node_identities")?.as_object()? {
        if id.is_empty()
            || !id.bytes().all(|b| b.is_ascii_digit())
            || (id.len() > 1 && id.starts_with('0'))
        {
            return None;
        }
        let key: [u8; 32] = bs58::decode(key.as_str()?)
            .into_vec()
            .ok()?
            .try_into()
            .ok()?;
        pairs.push((id.parse().ok()?, key));
    }
    pairs.sort_unstable_by_key(|(id, _)| *id);
    pairs.windows(2).all(|w| w[0].0 != w[1].0).then_some(pairs)
}

fn identities(body: &[u8]) {
    let value: Option<Value> = serde_json::from_slice(body).ok();
    let oracle = value.as_ref().and_then(oracle_identities);
    let hash = |pairs: &[(u32, [u8; 32])]| {
        let flat: Vec<u8> = pairs
            .iter()
            .flat_map(|(id, key)| id.to_be_bytes().into_iter().chain(*key))
            .collect();
        *blake3_upstream::hash(&flat).as_bytes()
    };
    if let Ok(ours) = records::parse_identities(HEIGHT, body) {
        let pairs = oracle
            .as_ref()
            .expect("the oracle reads every identity list we accept");
        assert_eq!(records::identities_hash(&ours), hash(pairs));
    }
    if let (Some(value), Some(pairs)) = (value, oracle) {
        let canonical = serde_json::to_vec(&value).expect("json");
        let ours = records::parse_identities(HEIGHT, &canonical).expect("canonical identities");
        assert_eq!(records::identities_hash(&ours), hash(&pairs));
    }
}

fn cache_canonical(bytes: &[u8]) {
    if let Ok(directory) = cache::decode(bytes) {
        assert_eq!(
            cache::encode(&directory),
            bytes,
            "the cache accepted a non-canonical encoding"
        );
    }
}

fuzz_target!(|input: &[u8]| {
    let Some((&which, body)) = input.split_first() else {
        return;
    };
    match which % 5 {
        0 => page(body),
        1 => identities(body),
        2 => cache_canonical(body),
        3 => {
            let _ = snapshot::parse_signed(body, &MAINNET, &MAINNET.directory);
        }
        _ => {
            let key = abci::wasm_key(&MAINNET, ProvenKey::ActiveRoles, 0);
            let _ = abci::proven_value(body, ProvenKey::ActiveRoles, &key, HEIGHT, &[0; 32]);
        }
    }
});
