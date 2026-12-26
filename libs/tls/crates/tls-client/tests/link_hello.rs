use std::cell::Cell;
use std::path::PathBuf;

use tls_client::{LinkClient, LinkConfig, LinkVerifier};
use tls_client_floor::{Entropy, Floor};

const LIBRARY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
const NOW: x509_verify::DateTime = x509_verify::DateTime {
    year: 2026,
    month: 12,
    day: 19,
    hour: 0,
    minute: 0,
    second: 0,
};
const SEED_LEN: usize = 2;
const HELLO_DRAW: usize = 32 + 32 + SEED_LEN;

struct Scripted {
    seed: u16,
    counter: Cell<u8>,
}

impl Entropy for Scripted {
    fn fill(&self, out: &mut [u8]) -> bool {
        let c = self.counter.get().wrapping_add(1);
        self.counter.set(c);
        out.fill(c);
        if out.len() == HELLO_DRAW {
            out[HELLO_DRAW - SEED_LEN..].copy_from_slice(&self.seed.to_be_bytes());
        }
        true
    }
}

struct Line {
    kind: String,
    seed: u16,
    record: Vec<u8>,
    blanks: Vec<(usize, usize)>,
}

fn unhex(s: &str) -> Vec<u8> {
    ct_hex::decode(s.as_bytes(), ct_hex::Alphabet::Lower).expect("hex")
}

fn read() -> (Vec<u8>, Vec<Line>) {
    let path = PathBuf::from(LIBRARY).join("lean/vectors/arti/link-hello.txt");
    let text = std::fs::read_to_string(&path).expect("the vector file");
    let mut hostname = Vec::new();
    let mut lines = Vec::new();
    for l in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
    {
        let mut words = l.split(' ');
        let kind = words.next().expect("a kind").to_string();
        if kind == "hostname" {
            hostname = unhex(words.next().expect("a name"));
            continue;
        }
        if kind == "orders" {
            continue;
        }
        let mut seed = None;
        let mut record = Vec::new();
        let mut blanks = Vec::new();
        for w in words {
            let (k, v) = w.split_once('=').expect("key=value");
            match k {
                "seed" => seed = Some(v.parse().expect("a u16")),
                "record" => record = unhex(v),
                _ => {
                    let (at, len) = v.split_once('+').expect("at+len");
                    blanks.push((at.parse().expect("at"), len.parse().expect("len")));
                }
            }
        }
        lines.push(Line {
            kind,
            seed: seed.expect("a seed"),
            record,
            blanks,
        });
    }
    (hostname, lines)
}

fn blank(record: &[u8], blanks: &[(usize, usize)]) -> Vec<u8> {
    let mut r = record.to_vec();
    for (at, len) in blanks {
        r[*at..*at + *len].fill(0);
    }
    r
}

fn hello_retry_request(first: &[u8]) -> Vec<u8> {
    const HRR_RANDOM: [u8; 32] = [
        0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8,
        0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8,
        0x33, 0x9c,
    ];
    let session_id = &first[44..76];
    let mut body = vec![3, 3];
    body.extend_from_slice(&HRR_RANDOM);
    body.push(32);
    body.extend_from_slice(session_id);
    body.extend_from_slice(&[0x13, 0x01, 0]);
    let exts = [0x00, 0x2b, 0, 2, 3, 4, 0x00, 0x33, 0, 2, 0x00, 0x17];
    body.extend_from_slice(&u16::try_from(exts.len()).expect("short").to_be_bytes());
    body.extend_from_slice(&exts);
    let mut msg = vec![2, 0];
    msg.extend_from_slice(&u16::try_from(body.len()).expect("short").to_be_bytes());
    msg.extend_from_slice(&body);
    let mut rec = vec![22, 3, 3];
    rec.extend_from_slice(&u16::try_from(msg.len()).expect("short").to_be_bytes());
    rec.extend_from_slice(&msg);
    rec
}

#[test]
fn link_hello_matches_arti() {
    let (hostname, lines) = read();
    let mut counts = [0usize; 2];
    for l in &lines {
        let provider = Floor::new(Scripted {
            seed: l.seed,
            counter: Cell::new(0),
        });
        let config = LinkConfig {
            verifier: LinkVerifier::new(),
            time: NOW,
        };
        let mut client = LinkClient::new(&provider, config, &hostname).expect("the client starts");
        let first = client.output().to_vec();
        let ours = match l.kind.as_str() {
            "hello" => {
                counts[0] += 1;
                first
            }
            "retry" => {
                counts[1] += 1;
                client.consume_output(first.len());
                let hrr = hello_retry_request(&first);
                assert_eq!(client.input(&hrr).expect("the retry is taken"), hrr.len());
                let out = client.output();
                assert_eq!(out[..6], [20, 3, 3, 0, 1, 1], "change_cipher_spec first");
                out[6..].to_vec()
            }
            k => panic!("unknown line kind {k}"),
        };
        assert_eq!(
            ct_hex::encode(&blank(&ours, &l.blanks), ct_hex::Case::Lower),
            ct_hex::encode(&l.record, ct_hex::Case::Lower),
            "{} seed {}",
            l.kind,
            l.seed
        );
    }
    assert_eq!(counts, [8, 8]);
    println!(
        "link hello: {} first and {} retried hellos match Arti's",
        counts[0], counts[1]
    );
}

fn orders_digest_line() -> Vec<u8> {
    let path = PathBuf::from(LIBRARY).join("lean/vectors/arti/link-hello.txt");
    let text = std::fs::read_to_string(&path).expect("the vector file");
    let line = text
        .lines()
        .find(|l| l.starts_with("orders "))
        .expect("an orders line");
    assert!(line.contains(" seeds=65536 "), "every seed");
    unhex(line.rsplit_once("sha256=").expect("a digest").1)
}

#[test]
fn extension_order_matches_rustls_for_every_seed() {
    use tls_client::Provider as _;
    use tls_client::link::hello::extension_order;
    use tls_client::provider::TranscriptHash as _;
    use tls_client::suite::{HashAlg, MAX_HASH_LEN};
    let provider = Floor::new(Scripted {
        seed: 0,
        counter: Cell::new(0),
    });
    let mut h = provider.hash(HashAlg::Sha256);
    for seed in 0..=u16::MAX {
        let (order, n) = extension_order(seed, false);
        for t in &order[..n] {
            h.update(&t.to_be_bytes());
        }
    }
    let mut digest = [0u8; MAX_HASH_LEN];
    let len = h.current(&mut digest);
    assert_eq!(digest[..len], orders_digest_line()[..]);
    println!("extension order: all 65536 seeds match rustls 0.23.46");
}
