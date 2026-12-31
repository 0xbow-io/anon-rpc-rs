#[path = "../../anon-rpc-tor/examples/tor_dudect/harness.rs"]
mod harness;

use anon_rpc_nym::lioness;
use anon_rpc_nym::packet::{ACK_CONTENT_LEN, AckKey};
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::sphinx::{self, HEADER_LEN, Hop, Route, Seeds};
use harness::{Budget, POOL, SplitMix, THRESHOLD, Tally, classes, pair, planted_eq};

const DEFAULT_SAMPLES: usize = 1_000_000;
const DEFAULT_SEED: u64 = 0x6e79_6d5f_6475_6465;
const PAYLOAD_LEN: usize = 2_048;
const DELAYS: sphinx::Delays = [0, 50_000_000, 50_000_000, 50_000_000];

type Check = fn(&mut Tally, &mut SplitMix, Budget);

const CHECKS: &[(&str, usize, Check)] = &[
    ("nym-header-secret", 1, header_secret),
    ("nym-seal-seeds", 1, seal_seeds),
    ("nym-seal-plaintext", 1, seal_plaintext),
    ("nym-lioness-encrypt-key", 4, lioness_encrypt_key),
    ("nym-lioness-decrypt-key", 4, lioness_decrypt_key),
    ("nym-lioness-decrypt-block", 4, lioness_decrypt_block),
    ("nym-ack-key", 64, ack_key),
];

fn route(rng: &mut SplitMix) -> Route {
    core::array::from_fn(|_| Hop {
        address: rng.array(),
        key: x25519::x25519_base(&rng.array()),
    })
}

fn built(route: &Route, seed: &[u8; 32]) -> ([u8; HEADER_LEN], Seeds) {
    let mut out = [0u8; HEADER_LEN];
    let seeds = sphinx::header(&mut Drbg::new(seed), route, &DELAYS, &[7; 32], &mut out);
    (out, seeds)
}

fn header_secret(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let route = route(rng);
    let inputs = classes(rng.array::<32>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        ["nym-header-secret", "header, planted", "header"],
        &inputs,
        |seed| built(&route, seed).0,
        |seed, _| planted_eq(seed, &fixed),
    );
}

fn seal(route: &Route, seed: &[u8; 32], payload: &[u8; PAYLOAD_LEN]) -> [u8; PAYLOAD_LEN] {
    let (_, seeds) = built(route, seed);
    let mut sealed = *payload;
    sphinx::seal_payload(&seeds, &mut sealed);
    sealed
}

fn seal_seeds(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let route = route(rng);
    let payload = rng.array();
    let inputs = classes(rng.array::<32>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        ["nym-seal-seeds", "seal by seed, planted", "seal by seed"],
        &inputs,
        |seed| seal(&route, seed, &payload),
        |seed, _| planted_eq(seed, &fixed),
    );
}

fn seal_plaintext(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let route = route(rng);
    let seed = rng.array();
    let inputs = classes(rng.array::<PAYLOAD_LEN>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        [
            "nym-seal-plaintext",
            "seal by plaintext, planted",
            "seal by plaintext",
        ],
        &inputs,
        |payload| seal(&route, &seed, payload),
        |payload, _| planted_eq(payload, &fixed),
    );
}

fn keyed(bytes: &[u8; lioness::KEY_LEN]) -> lioness::Key {
    let mut key = lioness::Key::zero();
    key.as_mut().copy_from_slice(bytes);
    key
}

type Cipher = fn(&lioness::Key, &mut [u8]);

fn by_key(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, names: [&str; 3], cipher: Cipher) {
    let block = rng.array::<PAYLOAD_LEN>();
    let inputs = classes(rng.array::<{ lioness::KEY_LEN }>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        names,
        &inputs,
        |key| {
            let mut out = block;
            cipher(&keyed(key), &mut out);
            out
        },
        |key, _| planted_eq(key, &fixed),
    );
}

fn lioness_encrypt_key(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let names = [
        "nym-lioness-encrypt-key",
        "encrypt by key, planted",
        "encrypt by key",
    ];
    by_key(tally, rng, budget, names, lioness::encrypt);
}

fn lioness_decrypt_key(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let names = [
        "nym-lioness-decrypt-key",
        "decrypt by key, planted",
        "decrypt by key",
    ];
    by_key(tally, rng, budget, names, lioness::decrypt);
}

fn lioness_decrypt_block(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let key = keyed(&rng.array());
    let inputs = classes(rng.array::<PAYLOAD_LEN>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        [
            "nym-lioness-decrypt-block",
            "decrypt by block, planted",
            "decrypt by block",
        ],
        &inputs,
        |block| {
            let mut out = *block;
            lioness::decrypt(&key, &mut out);
            out
        },
        |block, _| planted_eq(block, &fixed),
    );
}

fn ack_key(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let content = rng.array::<ACK_CONTENT_LEN>();
    let inputs = classes(rng.array::<32>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        [
            "nym-ack-key",
            "acknowledgement by key, planted",
            "acknowledgement by key",
        ],
        &inputs,
        |seed| AckKey::new(&mut Drbg::new(seed)).open(&content),
        |seed, _| planted_eq(seed, &fixed),
    );
}

fn fnv1a(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

fn main() {
    let mut args = std::env::args().skip(1);
    let samples = args
        .next()
        .and_then(|a| a.parse().ok())
        .unwrap_or(DEFAULT_SAMPLES);
    let filter = args.next().unwrap_or_default();
    let seed: u64 = args
        .next()
        .and_then(|a| a.parse().ok())
        .unwrap_or(DEFAULT_SEED);
    println!(
        "{samples} samples per measurement over {POOL} inputs, seed {seed}, threshold |t| > {THRESHOLD}, load {}",
        harness::load_average()
    );
    let mut tally = Tally::new();
    for (name, reps, check) in CHECKS {
        if name.contains(filter.as_str()) {
            let reps = *reps;
            let _dit = ecc_field::dit::Guard::set();
            check(
                &mut tally,
                &mut SplitMix(seed ^ fnv1a(name)),
                Budget { samples, reps },
            );
        }
    }
    println!();
    for row in &tally.rows {
        println!("{row}");
    }
    assert!(tally.leaks.is_empty(), "timing differs: {:?}", tally.leaks);
    assert!(
        tally.undetected.is_empty(),
        "the planted leak was not flagged: {:?}",
        tally.undetected
    );
}
