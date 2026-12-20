use std::hint::black_box;

use anon_rpc_tor::onion::keys::{KEY_LEN, TimePeriod, blind};
use anon_rpc_tor::onion::ntor::{HsNtorClient, MAC_LEN, ServiceKeys, hs_mac};
use curve25519::EdwardsPoint;
use x25519::{x25519, x25519_base};

use crate::handshakes::{auth_pair, secret_pair};
use crate::harness::{Budget, SplitMix, Tally, classes, pair, planted_eq};

const PROTOID: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1";
const T_HSVERIFY: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_verify";
const T_HSMAC: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_mac";
const REPLY_LEN: usize = KEY_LEN + MAC_LEN;
const HEADER: &[u8] = &[0; 32];
const PLAINTEXT_LEN: usize = 246;
const KEYS_LEN: usize = 128;
const PERIOD_LENGTH_MINUTES: u32 = 1440;
const PERIOD_OFFSET_S: u64 = 43_200;
const PERIOD_AT_S: u64 = 1_765_000_000;

struct Service {
    keys: ServiceKeys,
    secret: [u8; KEY_LEN],
    ephemeral: [u8; KEY_LEN],
}

fn mac_over(key_parts: &[&[u8]], message: &[u8]) -> [u8; MAC_LEN] {
    hs_mac(&key_parts.concat(), &[message])
}

impl Service {
    fn new(rng: &mut SplitMix) -> Self {
        let secret = rng.array();
        Self {
            keys: ServiceKeys {
                enc_key: x25519_base(&secret),
                auth_key: rng.array(),
                subcredential: rng.array(),
            },
            secret,
            ephemeral: rng.array(),
        }
    }

    fn reply(&self, entropy: &[u8; KEY_LEN]) -> [u8; REPLY_LEN] {
        let client = x25519_base(entropy);
        let server = x25519_base(&self.ephemeral);
        let shared_y = x25519(&self.ephemeral, &client);
        let shared_b = x25519(&self.secret, &client);
        let (auth_key, b) = (&self.keys.auth_key, &self.keys.enc_key);
        let verify = mac_over(
            &[&shared_y, &shared_b, auth_key, b, &client, &server, PROTOID],
            T_HSVERIFY,
        );
        let auth = mac_over(
            &[&verify, auth_key, b, &server, &client, PROTOID, b"Server"],
            T_HSMAC,
        );
        let mut reply = [0u8; REPLY_LEN];
        reply[..KEY_LEN].copy_from_slice(&server);
        reply[KEY_LEN..].copy_from_slice(&auth);
        reply
    }
}

fn finish(service: ServiceKeys, entropy: [u8; KEY_LEN], reply: &[u8]) -> ([u8; KEYS_LEN], bool) {
    let mut cell = Vec::new();
    let sent = HsNtorClient::start(service, entropy).encrypt(HEADER, &[], &mut cell);
    black_box(cell);
    let mut keys = [0u8; KEYS_LEN];
    let finished = sent.finish(black_box(reply));
    let accepted = finished.is_ok();
    if let Ok(mut reader) = finished {
        reader.squeeze(&mut keys);
    }
    (keys, accepted)
}

pub fn introduce(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let service = Service::new(rng).keys;
    let plaintext = rng.array::<PLAINTEXT_LEN>();
    let inputs = classes(rng.array::<KEY_LEN>(), || rng.array());
    let run = |entropy: &[u8; KEY_LEN]| {
        let mut cell = Vec::new();
        HsNtorClient::start(service, *entropy).encrypt(HEADER, &plaintext, &mut cell);
        cell
    };
    let fixed = run(&inputs[0][0]);
    pair(
        tally,
        rng,
        budget,
        [
            name,
            "hs-ntor INTRODUCE1 encrypt, planted: fixed vs random secret",
            "hs-ntor INTRODUCE1 encrypt: fixed vs random secret",
        ],
        &inputs,
        run,
        |_, cell| {
            planted_eq(
                &cell[cell.len() - MAC_LEN..],
                &fixed[fixed.len() - MAC_LEN..],
            )
        },
    );
}

pub fn hs_ntor_secret(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let service = Service::new(rng);
    let keys = service.keys;
    secret_pair(
        tally,
        rng,
        budget,
        [
            name,
            "hs-ntor client, planted: fixed vs random secret",
            "hs-ntor client: fixed vs random secret",
        ],
        |secret| service.reply(secret),
        |secret, reply| finish(keys, secret, reply),
    );
}

pub fn hs_ntor_auth(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let service = Service::new(rng);
    let keys = service.keys;
    let secret = rng.array::<KEY_LEN>();
    auth_pair(
        tally,
        rng,
        budget,
        [
            name,
            "hs-ntor client, planted: auth wrong in octet 0 vs 31",
            "hs-ntor client: auth wrong in octet 0 vs 31",
        ],
        &service.reply(&secret),
        KEY_LEN,
        |reply| finish(keys, secret, reply),
    );
}

pub fn blinding(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let period = TimePeriod::at(PERIOD_AT_S, PERIOD_LENGTH_MINUTES, PERIOD_OFFSET_S)
        .expect("a valid time period");
    let mut identity = || EdwardsPoint::mul_base(&rng.array()).compress();
    let inputs = classes(identity(), identity);
    let run = |identity: &[u8; KEY_LEN]| blind(identity, &period).expect("a valid identity");
    let fixed = run(&inputs[0][0]);
    pair(
        tally,
        rng,
        budget,
        [
            name,
            "key blinding, planted: fixed vs random identity",
            "key blinding: fixed vs random identity",
        ],
        &inputs,
        run,
        |_, blinded| planted_eq(&blinded.key, &fixed.key),
    );
}
