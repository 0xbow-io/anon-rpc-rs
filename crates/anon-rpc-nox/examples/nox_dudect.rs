#[path = "../../anon-rpc-tor/examples/tor_dudect/harness.rs"]
mod harness;

use anon_rpc_nox::lioness::{self, LionessKeys};
use anon_rpc_nox::rng::Drbg;
use anon_rpc_nox::sphinx::{self, HEADER_LEN, Hop, PACKET_LEN};
use anon_rpc_nox::surb::{self, PAD_MARKER, Recovery, Surb, TAG_LEN};
use harness::{Budget, POOL, SplitMix, THRESHOLD, Tally, classes, pair, planted_eq};

const DEFAULT_SAMPLES: usize = 1_000_000;
const DEFAULT_SEED: u64 = 0x6e6f_785f_6475_6465;
const PAYLOAD_LEN: usize = 1_024;
const MESSAGE_LEN: usize = 1_024;
const HOPS: usize = 3;
const PLANTED_REPEATS: usize = 32;
const ADDRESS: &[u8] = b"/ip4/192.0.2.1/tcp/443";

type Check = fn(&mut Tally, &mut SplitMix, Budget);

const CHECKS: &[(&str, usize, Check)] = &[
    ("nox-packet-secret", 1, packet_secret),
    ("nox-packet-plaintext", 1, packet_plaintext),
    ("nox-block-secret", 1, block_secret),
    ("nox-lioness-key", 4, lioness_key),
    ("nox-reply-plaintext", 1, reply_plaintext),
    ("nox-reply-tag", 1, reply_tag),
];

fn planted(a: &[u8], b: &[u8]) -> bool {
    (0..PLANTED_REPEATS).fold(true, |same, _| planted_eq(a, b) && same)
}

fn keys(rng: &mut SplitMix) -> [[u8; 32]; HOPS] {
    core::array::from_fn(|_| x25519::x25519_base(&rng.array()))
}

fn path(keys: &[[u8; 32]; HOPS]) -> [Hop<'_>; HOPS] {
    keys.each_ref().map(|key| Hop {
        key,
        address: ADDRESS,
    })
}

fn packet(keys: &[[u8; 32]; HOPS], seed: &[u8; 64], payload: &[u8]) -> Vec<u8> {
    sphinx::build_forward(&path(keys), payload, 0, &mut Drbg::new(seed))
        .expect("the path and the payload fit")
}

fn block(keys: &[[u8; 32]; HOPS], seed: &[u8; 64]) -> (Surb, Recovery) {
    surb::new_v2(&path(keys), 0, &mut Drbg::new(seed)).expect("the path fits")
}

fn packet_secret(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let keys = keys(rng);
    let payload = rng.array::<PAYLOAD_LEN>();
    let inputs = classes(rng.array::<64>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        [
            "nox-packet-secret",
            "packet by secret, planted",
            "packet by secret",
        ],
        &inputs,
        |seed| packet(&keys, seed, &payload),
        |seed, _| planted(seed, &fixed),
    );
}

fn packet_plaintext(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let keys = keys(rng);
    let seed = rng.array();
    let inputs = classes(rng.array::<PAYLOAD_LEN>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        [
            "nox-packet-plaintext",
            "packet by plaintext, planted",
            "packet by plaintext",
        ],
        &inputs,
        |payload| packet(&keys, &seed, payload),
        |payload, _| planted(payload, &fixed),
    );
}

fn block_secret(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let keys = keys(rng);
    let inputs = classes(rng.array::<64>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        [
            "nox-block-secret",
            "reply block by secret, planted",
            "reply block by secret",
        ],
        &inputs,
        |seed| block(&keys, seed).0.header.routing,
        |seed, _| planted(seed, &fixed),
    );
}

fn lioness_key(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let block = rng.array::<MESSAGE_LEN>();
    let inputs = classes(rng.array::<{ surb::KEYS_LEN }>(), || rng.array());
    let fixed = inputs[0][0];
    pair(
        tally,
        rng,
        budget,
        ["nox-lioness-key", "cipher by key, planted", "cipher by key"],
        &inputs,
        |bytes| {
            let keys = LionessKeys::from_bytes(bytes);
            let mut out = block;
            let sealed = lioness::encrypt(&keys, &mut out);
            let opened = lioness::decrypt(&keys, &mut out);
            (sealed.is_ok() && opened.is_ok(), out[0])
        },
        |bytes, _| planted_eq(bytes, &fixed),
    );
}

struct Replies {
    recovery: Recovery,
    surb: Surb,
    secrets: [[u8; 32]; HOPS],
}

impl Replies {
    fn new(rng: &mut SplitMix) -> Self {
        let secrets: [[u8; 32]; HOPS] = core::array::from_fn(|_| rng.array());
        let keys = secrets.each_ref().map(x25519::x25519_base);
        let (surb, recovery) = block(&keys, &rng.array());
        Self {
            recovery,
            surb,
            secrets,
        }
    }

    fn body(&self, mut packet: Vec<u8>) -> Box<[u8]> {
        for secret in &self.secrets {
            sphinx::node::peel(secret, &mut packet).expect("every hop peels its layer");
        }
        packet.split_off(HEADER_LEN).into_boxed_slice()
    }

    fn sealed(&self, message: &[u8]) -> Vec<u8> {
        self.surb.seal(message).expect("the message fits")
    }

    fn forged(&self, message: &[u8], at: usize) -> Vec<u8> {
        let mut packet = self.sealed(message);
        let keys = &self.surb.payload_keys;
        let body = &mut packet[HEADER_LEN..];
        lioness::decrypt(keys, body).expect("the body has its full length");
        assert_eq!(body[message.len() + TAG_LEN], PAD_MARKER);
        body[message.len() + at] ^= 1;
        lioness::encrypt(keys, body).expect("the body has its full length");
        packet
    }

    fn open(&self, body: &[u8]) -> Result<usize, surb::SurbError> {
        let mut body = body.to_vec();
        self.recovery.open(&mut body)
    }
}

fn reply_plaintext(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let replies = Replies::new(rng);
    let texts = classes(rng.array::<MESSAGE_LEN>(), || rng.array());
    let bodies: Vec<Box<[u8]>> = (0..2 * POOL)
        .map(|at| replies.body(replies.sealed(&texts[at % 2][at / 2])))
        .collect();
    let opens = |body: &[u8]| replies.open(body) == Ok(MESSAGE_LEN);
    assert!(bodies.iter().all(|body| opens(body)));
    let inputs = [0, 1].map(|class| (0..POOL).map(|at| 2 * at + class).collect::<Vec<usize>>());
    let fixed = bodies[0].clone();
    pair(
        tally,
        rng,
        budget,
        [
            "nox-reply-plaintext",
            "reply by plaintext, planted",
            "reply by plaintext",
        ],
        &inputs,
        |at| replies.open(&bodies[*at]),
        |at, _| planted(&bodies[*at], &fixed),
    );
}

fn reply_tag(tally: &mut Tally, rng: &mut SplitMix, budget: Budget) {
    let replies = Replies::new(rng);
    let text = rng.array::<MESSAGE_LEN>();
    let forged = [0, TAG_LEN - 1].map(|at| replies.body(replies.forged(&text, at)));
    let bodies: Vec<Box<[u8]>> = (0..2 * POOL).map(|at| forged[at % 2].clone()).collect();
    for body in &bodies {
        assert_eq!(replies.open(body), Err(surb::SurbError::Tag));
    }
    let wrong = [0, TAG_LEN - 1].map(|at| {
        let mut tag = [0u8; TAG_LEN];
        tag[at] = 1;
        tag
    });
    let inputs = [0, 1].map(|class| (0..POOL).map(|at| 2 * at + class).collect::<Vec<usize>>());
    pair(
        tally,
        rng,
        budget,
        ["nox-reply-tag", "forged reply, planted", "forged reply"],
        &inputs,
        |at| replies.open(&bodies[*at]),
        |at, _| planted(&wrong[*at % 2], &[0; TAG_LEN]),
    );
}

const _: () = assert!(PACKET_LEN > MESSAGE_LEN);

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
