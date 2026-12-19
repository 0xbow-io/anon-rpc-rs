use std::collections::BTreeMap;
use std::path::PathBuf;

use tls_client::Provider as _;
use tls_client::prf::{self, CLIENT_FINISHED, MASTER_SECRET_LEN, RANDOM_LEN, SERVER_FINISHED};
use tls_client::provider::TranscriptHash as _;
use tls_client::suite::{HashAlg, MAX_HASH_LEN};
use tls_client_floor::Floor;

const LIBRARY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const CHECKS_PER_LINE: usize = 4;
const LINES: usize = 9;

fn no_entropy(_: &mut [u8]) -> bool {
    false
}

const P: Floor = Floor::new(no_entropy);

fn unhex(s: &str) -> Vec<u8> {
    ct_hex::decode(s.as_bytes(), ct_hex::Alphabet::Lower).expect("hex")
}

fn hash(alg: HashAlg, parts: &[&[u8]]) -> Vec<u8> {
    let mut h = P.hash(alg);
    for p in parts {
        h.update(p);
    }
    let mut out = [0u8; MAX_HASH_LEN];
    let n = h.current(&mut out);
    out[..n].to_vec()
}

#[test]
fn tls12_key_schedules() {
    let path = PathBuf::from(LIBRARY).join("lean/vectors/tls12/key-schedule.txt");
    let text = std::fs::read_to_string(&path).expect("the vector file");
    let mut checks = 0;
    let mut lines = 0;
    for l in text.lines().filter(|l| l.starts_with("tls12 ")) {
        lines += 1;
        let f: BTreeMap<&str, Vec<u8>> = l
            .split(' ')
            .skip(1)
            .filter_map(|w| w.split_once('='))
            .filter(|(k, _)| !matches!(*k, "group" | "hash" | "suite"))
            .map(|(k, v)| (k, unhex(v)))
            .collect();
        let alg = if l.contains(" hash=sha384 ") {
            HashAlg::Sha384
        } else {
            HashAlg::Sha256
        };
        let session_hash = hash(alg, &[&f["messages"]]);
        let master: [u8; MASTER_SECRET_LEN] = f["master"][..].try_into().expect("48 octets");
        let cr: [u8; RANDOM_LEN] = f["client_random"][..].try_into().expect("32 octets");
        let sr: [u8; RANDOM_LEN] = f["server_random"][..].try_into().expect("32 octets");
        let ems = prf::extended_master_secret(&P, alg, &f["pms"], &session_hash);
        assert_eq!(ems, master, "{l}");
        let mut kb = vec![0u8; f["key_block"].len()];
        prf::key_block(&P, alg, &master, &sr, &cr, &mut kb).expect("within bounds");
        assert_eq!(kb, f["key_block"], "{l}");
        let cv = prf::verify_data(&P, alg, &master, CLIENT_FINISHED, &session_hash);
        assert_eq!(cv[..], f["client_verify"][..], "{l}");
        let server_hash = hash(alg, &[&f["messages"], &f["client_finished"]]);
        let sv = prf::verify_data(&P, alg, &master, SERVER_FINISHED, &server_hash);
        assert_eq!(sv[..], f["server_verify"][..], "{l}");
        checks += CHECKS_PER_LINE;
    }
    assert_eq!(lines, LINES);
    println!("TLS 1.2 key schedules: {lines} handshakes, {checks} checks");
}
