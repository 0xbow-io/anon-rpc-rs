#![no_main]

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use anon_rpc_tor::upgrade::{self, DirCache};
use libfuzzer_sys::fuzz_target;
use rusqlite::{Connection, params};

const SCHEMA: &str = "
  CREATE TABLE TorSchemaMeta (name TEXT NOT NULL PRIMARY KEY, version INTEGER NOT NULL, readable_by INTEGER NOT NULL);
  INSERT INTO TorSchemaMeta (name, version, readable_by) VALUES ('TorDirStorage', 3, 0);
  CREATE TABLE ExtDocs (digest TEXT PRIMARY KEY NOT NULL, created DATE NOT NULL, expires DATE NOT NULL, type TEXT NOT NULL, filename TEXT NOT NULL);
  CREATE TABLE Microdescs (sha256_digest TEXT PRIMARY KEY NOT NULL, last_listed DATE NOT NULL, contents BLOB NOT NULL);
  CREATE TABLE Authcerts (id_digest TEXT NOT NULL, sk_digest TEXT NOT NULL, published DATE NOT NULL, expires DATE NOT NULL, contents BLOB NOT NULL, PRIMARY KEY (id_digest, sk_digest));
  CREATE TABLE Consensuses (valid_after DATE NOT NULL, fresh_until DATE NOT NULL, valid_until DATE NOT NULL, flavor TEXT NOT NULL, pending BOOLEAN NOT NULL, sha3_of_signed_part TEXT NOT NULL, digest TEXT NOT NULL, FOREIGN KEY (digest) REFERENCES ExtDocs (digest) ON DELETE CASCADE);
";
const PAGE_SIZES: [u32; 4] = [512, 1_024, 4_096, 65_536];
const ROWS_MAX: usize = 96;
const CONTENT_BYTES_MAX: usize = 9_000;
static NEXT: AtomicU64 = AtomicU64::new(0);

struct Bytes<'a>(&'a [u8]);

impl Bytes<'_> {
    fn u8(&mut self) -> u8 {
        let Some((first, rest)) = self.0.split_first() else {
            return 0;
        };
        self.0 = rest;
        *first
    }

    fn u16(&mut self) -> u16 {
        u16::from_be_bytes([self.u8(), self.u8()])
    }
}

fn temp_path() -> PathBuf {
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("upgrade-import-{}-{n}.sqlite3", std::process::id()))
}

fn microdesc(b: &mut Bytes<'_>, index: usize) -> String {
    let len = usize::from(b.u16()) % CONTENT_BYTES_MAX;
    let mut text = format!("onion-key\nntor-onion-key {index}\n");
    text.push_str(&"x".repeat(len));
    match b.u8() % 8 {
        0 => text.insert(0, ' '),
        1 => {}
        _ => text.push('\n'),
    }
    text
}

struct Built {
    bytes: Vec<u8>,
    expected: DirCache,
}

fn build(b: &mut Bytes<'_>) -> Built {
    let path = temp_path();
    let conn = Connection::open(&path).expect("open");
    let page_size = PAGE_SIZES[usize::from(b.u8()) % PAGE_SIZES.len()];
    conn.execute_batch(&format!("PRAGMA page_size = {page_size}; PRAGMA journal_mode = DELETE;"))
        .expect("pragma");
    conn.execute_batch(SCHEMA).expect("schema");
    let digest = format!("sha3-256-{}", "ab".repeat(32));
    let file = format!("con_microdesc_{digest}");
    conn.execute(
        "INSERT INTO ExtDocs VALUES (?1, '2026-01-01 00:00:00', '2026-01-05 00:00:00', 'con_microdesc', ?2)",
        params![digest, file],
    )
    .expect("extdocs");
    conn.execute(
        "INSERT INTO Consensuses VALUES ('2026-01-01 00:00:00', '2026-01-01 01:00:00', '2026-01-01 03:00:00', 'microdesc', 0, 'x', ?1)",
        params![digest],
    )
    .expect("consensus");
    let rows = usize::from(b.u8()) % ROWS_MAX;
    let mut listed: Vec<(String, i64, String)> = Vec::new();
    for index in 0..rows {
        let day = b.u8() % 28 + 1;
        let last = format!("2026-01-{day:02} 00:00:00.0+00:00");
        let text = microdesc(b, index);
        let as_blob = b.u8() % 2 == 0;
        let key = format!("{index:064}");
        if as_blob {
            conn.execute("INSERT INTO Microdescs VALUES (?1, ?2, ?3)", params![key, last, text.as_bytes()])
        } else {
            conn.execute("INSERT INTO Microdescs VALUES (?1, ?2, ?3)", params![key, last, text])
        }
        .expect("microdesc");
        let rowid = conn.last_insert_rowid();
        if text.starts_with("onion-key\n") && text.ends_with('\n') {
            listed.push((last, rowid, text));
        }
    }
    let cert = "dir-key-certificate-version 3\nfingerprint x\n".to_owned();
    conn.execute(
        "INSERT INTO Authcerts VALUES ('a', 'b', '2026-01-01', '2027-01-01', ?1)",
        params![cert],
    )
    .expect("cert");
    drop(conn);
    let bytes = std::fs::read(&path).expect("read back");
    let _ = std::fs::remove_file(&path);
    listed.sort_by_key(|row| row.1);
    let microdescs: Vec<u8> = listed.iter().flat_map(|(_, _, text)| text.bytes()).collect();
    let expected = DirCache {
        consensus_blob: format!("dir_blobs/{file}"),
        blobs: vec![format!("dir_blobs/{file}")],
        certs: cert.into_bytes(),
        microdescs,
        microdescs_count: listed.len(),
    };
    Built { bytes, expected }
}

fn json_mode(body: &[u8]) {
    let ours = upgrade::guard_set(body).is_ok() || upgrade::build_time_list(body).is_ok();
    if ours {
        assert!(
            serde_json::from_slice::<serde_json::Value>(body).is_ok(),
            "the importer accepts only JSON that serde_json accepts"
        );
    }
}

fuzz_target!(|data: &[u8]| {
    let Some((&mode, body)) = data.split_first() else {
        return;
    };
    match mode % 4 {
        0 => {
            let _ = upgrade::dir_cache(body);
        }
        1 => json_mode(body),
        _ => {
            let mut b = Bytes(body);
            let built = build(&mut b);
            assert_eq!(
                upgrade::dir_cache(built.bytes.as_slice()).as_ref(),
                Ok(&built.expected),
                "the importer reads what rusqlite wrote"
            );
            let mut torn = built.bytes;
            let at = usize::from(b.u16()) * 7 % torn.len();
            torn[at] ^= b.u8() | 1;
            let _ = upgrade::dir_cache(torn.as_slice());
            torn.truncate(at);
            let _ = upgrade::dir_cache(torn.as_slice());
        }
    }
});
