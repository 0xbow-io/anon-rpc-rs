use std::fmt::Write as _;

use anon_rpc_tor::path::state::{decode_cbt, decode_guards};
use anon_rpc_tor::upgrade::{ARTI_DIR_DB, ARTI_DIR_LOCK, ARTI_GUARDS, ARTI_TIMEOUTS};
use anon_rpc_tor_native::Area;
use anon_rpc_tor_sim::dirauth::{self, CONSENSUS_LIFETIME_S, FRESH_S};

use crate::disk::Files;

const PAGE_BYTES: usize = 4_096;
const HEADER_BYTES: usize = 100;
const LEAF_HEADER_BYTES: usize = 8;
const INTERIOR_HEADER_BYTES: usize = 12;
const LOCAL_BYTES_MAX: usize = PAGE_BYTES - 35;
const BUCKET_WIDTH_MS: u32 = 10;
const CHILDREN_PER_PAGE: usize = 200;
const FIRST_MICRODESC_PAGE: usize = 4;
const SCHEMA_VERSION: i64 = 3;
pub const CLAIMED_RECORD_BYTES: u64 = 1 << 40;

pub const SCHEMA: [(&str, &str); 5] = [
    (
        "TorSchemaMeta",
        "CREATE TABLE TorSchemaMeta (name TEXT NOT NULL PRIMARY KEY, version INTEGER NOT NULL, readable_by INTEGER NOT NULL)",
    ),
    (
        "ExtDocs",
        "CREATE TABLE ExtDocs (digest TEXT PRIMARY KEY NOT NULL, created DATE NOT NULL, expires DATE NOT NULL, type TEXT NOT NULL, filename TEXT NOT NULL)",
    ),
    (
        "Microdescs",
        "CREATE TABLE Microdescs (sha256_digest TEXT PRIMARY KEY NOT NULL, last_listed DATE NOT NULL, contents BLOB NOT NULL)",
    ),
    (
        "Authcerts",
        "CREATE TABLE Authcerts (id_digest TEXT NOT NULL, sk_digest TEXT NOT NULL, published DATE NOT NULL, expires DATE NOT NULL, contents BLOB NOT NULL, PRIMARY KEY (id_digest, sk_digest))",
    ),
    (
        "Consensuses",
        "CREATE TABLE Consensuses (valid_after DATE NOT NULL, fresh_until DATE NOT NULL, valid_until DATE NOT NULL, flavor TEXT NOT NULL, pending BOOLEAN NOT NULL, sha3_of_signed_part TEXT NOT NULL, digest TEXT NOT NULL)",
    ),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Col {
    Int(i64),
    Text(String),
}

pub type Rows = Vec<Vec<Col>>;

fn varint(out: &mut Vec<u8>, value: u64) {
    let mut groups = Vec::new();
    let mut rest = value;
    groups.push(u8::try_from(rest & 0x7f).expect("seven bits"));
    rest >>= 7;
    while rest > 0 {
        groups.push(u8::try_from(rest & 0x7f).expect("seven bits") | 0x80);
        rest >>= 7;
    }
    assert!(groups.len() <= 8, "the writer stays under 2^56");
    out.extend(groups.iter().rev());
}

pub fn record(columns: &[Col]) -> Vec<u8> {
    let mut header = Vec::new();
    let mut body = Vec::new();
    for column in columns {
        match column {
            Col::Int(value) => {
                varint(&mut header, 6);
                body.extend_from_slice(&value.to_be_bytes());
            }
            Col::Text(text) => {
                varint(
                    &mut header,
                    13 + 2 * u64::try_from(text.len()).expect("short"),
                );
                body.extend_from_slice(text.as_bytes());
            }
        }
    }
    assert!(header.len() < 127, "a one-byte header length");
    let mut out = vec![u8::try_from(header.len() + 1).expect("short")];
    out.extend(header);
    out.extend(body);
    out
}

struct Pages {
    pages: Vec<Vec<u8>>,
}

fn put16(page: &mut [u8], at: usize, value: usize) {
    page[at..at + 2].copy_from_slice(&u16::try_from(value).expect("in a page").to_be_bytes());
}

fn page_of(kind: u8, header_at: usize, cells: &[Vec<u8>], right: Option<u32>) -> Vec<u8> {
    let mut page = vec![0_u8; PAGE_BYTES];
    page[header_at] = kind;
    put16(&mut page, header_at + 3, cells.len());
    let pointers_at = header_at
        + if right.is_some() {
            INTERIOR_HEADER_BYTES
        } else {
            LEAF_HEADER_BYTES
        };
    let mut content = PAGE_BYTES;
    for (index, cell) in cells.iter().enumerate() {
        content -= cell.len();
        page[content..content + cell.len()].copy_from_slice(cell);
        put16(&mut page, pointers_at + 2 * index, content);
    }
    assert!(
        pointers_at + 2 * cells.len() <= content,
        "the cells fit the page"
    );
    put16(&mut page, header_at + 5, content);
    if let Some(right) = right {
        page[header_at + 8..header_at + 12].copy_from_slice(&right.to_be_bytes());
    }
    page
}

fn fits(cells: &[Vec<u8>], next: &[u8], header: usize) -> bool {
    let used: usize = cells.iter().map(|cell| cell.len() + 2).sum();
    header + used + next.len() + 2 <= PAGE_BYTES
}

impl Pages {
    fn push(&mut self, page: Vec<u8>) -> u32 {
        self.pages.push(page);
        u32::try_from(self.pages.len() + 1).expect("few pages")
    }

    fn table(&mut self, rows: &[Vec<u8>]) -> u32 {
        let mut level: Vec<(u32, u64)> = Vec::new();
        let mut cells: Vec<Vec<u8>> = Vec::new();
        let mut last = 0;
        for (index, payload) in rows.iter().enumerate() {
            assert!(
                payload.len() <= LOCAL_BYTES_MAX,
                "the writer keeps records local"
            );
            let rowid = u64::try_from(index + 1).expect("few rows");
            let mut cell = Vec::new();
            varint(&mut cell, u64::try_from(payload.len()).expect("short"));
            varint(&mut cell, rowid);
            cell.extend_from_slice(payload);
            if !fits(&cells, &cell, LEAF_HEADER_BYTES) {
                let page = self.push(page_of(0x0d, 0, &cells, None));
                level.push((page, last));
                cells.clear();
            }
            cells.push(cell);
            last = rowid;
        }
        let page = self.push(page_of(0x0d, 0, &cells, None));
        level.push((page, last));
        self.interior(level)
    }

    fn interior(&mut self, mut level: Vec<(u32, u64)>) -> u32 {
        // Bound: each turn packs a level into fewer pages, down to one.
        while level.len() > 1 {
            let mut upper = Vec::new();
            for group in level.chunks(CHILDREN_PER_PAGE) {
                let (&(right, key), left) = group.split_last().expect("a child");
                let cells: Vec<Vec<u8>> = left
                    .iter()
                    .map(|(child, key)| {
                        let mut cell = child.to_be_bytes().to_vec();
                        varint(&mut cell, *key);
                        cell
                    })
                    .collect();
                let page = self.push(page_of(0x05, 0, &cells, Some(right)));
                upper.push((page, key));
            }
            level = upper;
        }
        level[0].0
    }
}

pub fn database(tables: &[(&str, Rows)]) -> Vec<u8> {
    let mut pages = Pages { pages: Vec::new() };
    let mut schema = Vec::new();
    for (name, rows) in tables {
        let payloads: Vec<Vec<u8>> = rows.iter().map(|row| record(row)).collect();
        let root = pages.table(&payloads);
        let sql = SCHEMA
            .iter()
            .find(|(table, _)| table == name)
            .map_or_else(String::new, |(_, sql)| (*sql).to_owned());
        schema.push(record(&[
            Col::Text("table".to_owned()),
            Col::Text((*name).to_owned()),
            Col::Text((*name).to_owned()),
            Col::Int(i64::from(root)),
            Col::Text(sql),
        ]));
    }
    let schema_cells: Vec<Vec<u8>> = schema
        .iter()
        .enumerate()
        .map(|(index, payload)| {
            let mut cell = Vec::new();
            varint(&mut cell, u64::try_from(payload.len()).expect("short"));
            varint(&mut cell, u64::try_from(index + 1).expect("few"));
            cell.extend_from_slice(payload);
            cell
        })
        .collect();
    let mut first = page_of(0x0d, HEADER_BYTES, &schema_cells, None);
    let count = u32::try_from(pages.pages.len() + 1).expect("few pages");
    first[..HEADER_BYTES].copy_from_slice(&file_header(count));
    let mut out = first;
    for page in pages.pages {
        out.extend(page);
    }
    out
}

fn file_header(pages: u32) -> [u8; HEADER_BYTES] {
    let mut header = [0_u8; HEADER_BYTES];
    header[..16].copy_from_slice(b"SQLite format 3\0");
    header[16..18].copy_from_slice(&u16::try_from(PAGE_BYTES).expect("4096").to_be_bytes());
    header[18] = 1;
    header[19] = 1;
    header[21] = 64;
    header[22] = 32;
    header[23] = 32;
    header[24..28].copy_from_slice(&1_u32.to_be_bytes());
    header[28..32].copy_from_slice(&pages.to_be_bytes());
    header[40..44].copy_from_slice(&1_u32.to_be_bytes());
    header[44..48].copy_from_slice(&4_u32.to_be_bytes());
    header[56..60].copy_from_slice(&1_u32.to_be_bytes());
    header[92..96].copy_from_slice(&1_u32.to_be_bytes());
    header[96..100].copy_from_slice(&3_045_000_u32.to_be_bytes());
    header
}

fn text(value: &str) -> Col {
    Col::Text(value.to_owned())
}

fn date(unix_s: u64) -> String {
    format!("{}.0+00:00", dirauth::utc(unix_s))
}

fn rfc3339(unix_s: u64) -> String {
    format!("{}Z", dirauth::utc(unix_s).replace(' ', "T"))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, byte| {
        let _ = write!(out, "{byte:02x}");
        out
    })
}

pub fn guards_json(ours: &[u8]) -> String {
    let set = decode_guards(ours).expect("the run stored readable guards");
    let ids = |ids: &anon_rpc_tor::path::relay::RelayIds| {
        format!(
            r#"{{"ed25519":"{}","rsa":"{}"}}"#,
            dirauth::b64(&ids.ed25519),
            hex(&ids.rsa)
        )
    };
    let optional =
        |value: Option<u64>| value.map_or("null".to_owned(), |s| format!("\"{}\"", rfc3339(s)));
    let guards: Vec<String> = set
        .sample()
        .iter()
        .map(|guard| {
            let ([a, b, c, d], port) = guard.addrs.ipv4;
            format!(
                r#"{{"id":{},"orports":["{a}.{b}.{c}.{d}:{port}"],"added_at":"{}","added_by":{{"crate":"tor-guardmgr","version":"0.49.0"}},"disabled":null,"confirmed_at":{},"unlisted_since":{}}}"#,
                ids(&guard.ids),
                rfc3339(guard.added_at_s),
                optional(guard.confirmed_at_s),
                optional(guard.unlisted_since_s)
            )
        })
        .collect();
    let confirmed: Vec<String> = set.confirmed().iter().map(ids).collect();
    format!(
        "{{\n  \"default\": {{\"guards\": [{}], \"confirmed\": [{}]}},\n  \"restricted\": {{\"guards\": [], \"confirmed\": []}}\n}}",
        guards.join(","),
        confirmed.join(",")
    )
}

pub fn timeouts_json(ours: &[u8]) -> String {
    let cbt = decode_cbt(ours).expect("the run stored a readable history");
    let mut bins: std::collections::BTreeMap<u32, u32> = std::collections::BTreeMap::new();
    for time_ms in cbt.times() {
        let center = time_ms / BUCKET_WIDTH_MS * BUCKET_WIDTH_MS + BUCKET_WIDTH_MS / 2;
        *bins.entry(center).or_default() += 1;
    }
    let bins: Vec<String> = bins.iter().map(|(ms, n)| format!("[{ms},{n}]")).collect();
    format!(
        "{{\"version\":1,\"histogram\":[{}],\"current_timeout\":60000}}",
        bins.join(",")
    )
}

pub struct Cache {
    pub db: Vec<u8>,
    pub blob_name: String,
}

fn split_docs(text: &str, start: &str) -> Vec<String> {
    let marker = format!("\n{start}");
    let mut docs = Vec::new();
    let mut rest = text;
    // Bound: each turn removes one document from the text.
    while !rest.is_empty() {
        let end = rest
            .get(1..)
            .and_then(|tail| tail.find(&marker))
            .map_or(rest.len(), |at| at + 2);
        docs.push(rest[..end].to_owned());
        rest = &rest[end..];
    }
    docs
}

pub fn cache(
    consensus: &str,
    certs: &str,
    microdescs: &str,
    valid_after_s: u64,
    claim: bool,
) -> Cache {
    let digest_hex = hex(&sha2_hmac::sha256(consensus.as_bytes()));
    let digest = format!("sha3-256-{digest_hex}");
    let blob = format!("con_microdesc_{digest}");
    let listed = date(valid_after_s);
    let meta = vec![vec![
        text("TorDirStorage"),
        Col::Int(SCHEMA_VERSION),
        Col::Int(0),
    ]];
    let ext = vec![vec![
        text(&digest),
        text(&dirauth::utc(valid_after_s)),
        text(&date(valid_after_s + 4 * 86_400)),
        text("con_microdesc"),
        text(&blob),
    ]];
    let mds: Rows = split_docs(microdescs, "onion-key")
        .into_iter()
        .map(|doc| {
            vec![
                text(&hex(&sha2_hmac::sha256(doc.as_bytes()))),
                text(&listed),
                Col::Text(doc),
            ]
        })
        .collect();
    let certs: Rows = split_docs(certs, "dir-key-certificate-version")
        .into_iter()
        .map(|doc| {
            vec![
                text("id"),
                text(&hex(doc.as_bytes()).chars().take(40).collect::<String>()),
                text(&listed),
                text(&listed),
                Col::Text(doc),
            ]
        })
        .collect();
    let consensuses = vec![vec![
        text(&listed),
        text(&date(valid_after_s + FRESH_S)),
        text(&date(valid_after_s + CONSENSUS_LIFETIME_S)),
        text("microdesc"),
        Col::Int(0),
        text(&digest_hex),
        text(&digest),
    ]];
    let mut db = database(&[
        ("TorSchemaMeta", meta),
        ("ExtDocs", ext),
        ("Microdescs", mds),
        ("Authcerts", certs),
        ("Consensuses", consensuses),
    ]);
    if claim {
        claim_huge_record(&mut db);
    }
    Cache {
        db,
        blob_name: format!("dir_blobs/{blob}"),
    }
}

fn claim_huge_record(db: &mut [u8]) {
    let start = (FIRST_MICRODESC_PAGE - 1) * PAGE_BYTES;
    let page = &mut db[start..start + PAGE_BYTES];
    let cell_at = usize::from(u16::from_be_bytes([page[8], page[9]]));
    let mut claimed = Vec::new();
    varint(&mut claimed, CLAIMED_RECORD_BYTES);
    page[cell_at..cell_at + claimed.len()].copy_from_slice(&claimed);
}

pub fn plant(
    files: &mut Files,
    guards: Option<String>,
    timeouts: Option<String>,
    cache: Option<(Cache, String)>,
) {
    let mut put = |area: Area, name: &str, bytes: Vec<u8>| {
        files.map.insert((area, name.to_owned()), bytes);
    };
    if let Some(guards) = guards {
        put(Area::State, ARTI_GUARDS, guards.into_bytes());
    }
    if let Some(timeouts) = timeouts {
        put(Area::State, ARTI_TIMEOUTS, timeouts.into_bytes());
    }
    if let Some((cache, consensus)) = cache {
        put(Area::Cache, ARTI_DIR_DB, cache.db);
        put(Area::Cache, ARTI_DIR_LOCK, Vec::new());
        put(Area::Cache, &cache.blob_name, consensus.into_bytes());
    }
}
