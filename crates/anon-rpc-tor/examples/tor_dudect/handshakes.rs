use std::hint::black_box;

use anon_rpc_tor::crypt::TOR1_MATERIAL_LEN;
use anon_rpc_tor::handshake::{
    FAST_KEY_LEN, FastClient, NTOR_REPLY_LEN, NTOR3_CIRCUIT_VERIFICATION, Ntor3Client, Ntor3Key,
    NtorClient, NtorKey, kdf_tor,
};
use keccak_kmac::Sha3_256;
use sha2_hmac::{Hmac, Sha256};
use x25519::{x25519, x25519_base};

use crate::harness::{Budget, POOL, SplitMix, Tally, classes, pair, planted_eq};

const KEY_LEN: usize = 32;
const RSA_ID_LEN: usize = 20;
const ED_ID_LEN: usize = 32;
const NTOR3_MAC_LEN: usize = 32;
const NTOR_PROTOID: &[u8] = b"ntor-curve25519-sha256-1";
const NTOR_T_MAC: &[u8] = b"ntor-curve25519-sha256-1:mac";
const NTOR_T_VERIFY: &[u8] = b"ntor-curve25519-sha256-1:verify";
const NTOR3_PROTOID: &[u8] = b"ntor3-curve25519-sha3_256-1";
const NTOR3_T_VERIFY: &[u8] = b"ntor3-curve25519-sha3_256-1:verify";
const NTOR3_T_AUTH: &[u8] = b"ntor3-curve25519-sha3_256-1:auth_final";
const NTOR3_MESSAGE: &[u8] = &[2, 1, 0];
const NTOR3_REPLY_LEN: usize = KEY_LEN + NTOR3_MAC_LEN;
const FAST_REPLY_LEN: usize = 2 * FAST_KEY_LEN;
const NTOR_KEYS_LEN: usize = TOR1_MATERIAL_LEN;
const NTOR3_KEYS_LEN: usize = TOR1_MATERIAL_LEN;

fn hmac_sha256(key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut mac = Hmac::<Sha256>::new(key);
    for part in parts {
        mac.update(part);
    }
    mac.finalize()
}

fn sha3_tweaked(tweak: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut hash = Sha3_256::new();
    hash.update(&(tweak.len() as u64).to_be_bytes());
    hash.update(tweak);
    for part in parts {
        hash.update(part);
    }
    hash.finalize()
}

fn concat<const N: usize>(head: &[u8], tail: &[u8]) -> [u8; N] {
    let mut out = [0u8; N];
    out[..head.len()].copy_from_slice(head);
    out[head.len()..].copy_from_slice(tail);
    out
}

struct Relay {
    rsa_id: [u8; RSA_ID_LEN],
    ed_id: [u8; ED_ID_LEN],
    secret: [u8; KEY_LEN],
    onion_key: [u8; KEY_LEN],
    ephemeral: [u8; KEY_LEN],
    fast: [u8; FAST_KEY_LEN],
}

impl Relay {
    fn new(rng: &mut SplitMix) -> Self {
        let secret = rng.array();
        Self {
            rsa_id: rng.array(),
            ed_id: rng.array(),
            secret,
            onion_key: x25519_base(&secret),
            ephemeral: rng.array(),
            fast: rng.array(),
        }
    }

    fn ntor_key(&self) -> NtorKey {
        NtorKey {
            rsa_id: self.rsa_id,
            onion_key: self.onion_key,
        }
    }

    fn ntor3_key(&self) -> Ntor3Key {
        Ntor3Key {
            ed_id: self.ed_id,
            onion_key: self.onion_key,
        }
    }

    fn shared(&self, client: &[u8; KEY_LEN]) -> ([u8; KEY_LEN], [u8; KEY_LEN], [u8; KEY_LEN]) {
        let server = x25519_base(&self.ephemeral);
        (
            server,
            x25519(&self.ephemeral, client),
            x25519(&self.secret, client),
        )
    }

    fn ntor_reply(&self, entropy: &[u8; KEY_LEN]) -> [u8; NTOR_REPLY_LEN] {
        let client = x25519_base(entropy);
        let (server, shared_y, shared_b) = self.shared(&client);
        let (id, b) = (&self.rsa_id, &self.onion_key);
        let verify = hmac_sha256(
            NTOR_T_VERIFY,
            &[&shared_y, &shared_b, id, b, &client, &server, NTOR_PROTOID],
        );
        let auth = hmac_sha256(
            NTOR_T_MAC,
            &[&verify, id, b, &server, &client, NTOR_PROTOID, b"Server"],
        );
        concat(&server, &auth)
    }

    fn ntor3_reply(&self, onionskin: &[u8]) -> [u8; NTOR3_REPLY_LEN] {
        let client: [u8; KEY_LEN] = onionskin[ED_ID_LEN + KEY_LEN..][..KEY_LEN]
            .try_into()
            .expect("the onionskin holds the client key");
        let message_mac = &onionskin[onionskin.len() - NTOR3_MAC_LEN..];
        let (server, shared_y, shared_b) = self.shared(&client);
        let (id, b) = (&self.ed_id, &self.onion_key);
        let verification = NTOR3_CIRCUIT_VERIFICATION;
        let verification_len = (verification.len() as u64).to_be_bytes();
        let verify = sha3_tweaked(
            NTOR3_T_VERIFY,
            &[
                &shared_y,
                &shared_b,
                id,
                b,
                &client,
                &server,
                NTOR3_PROTOID,
                &verification_len,
                verification,
            ],
        );
        let auth = sha3_tweaked(
            NTOR3_T_AUTH,
            &[
                &verify,
                id,
                b,
                &server,
                &client,
                message_mac,
                &0u64.to_be_bytes(),
                NTOR3_PROTOID,
                b"Server",
            ],
        );
        concat(&server, &auth)
    }

    fn fast_reply(&self, entropy: &[u8; FAST_KEY_LEN]) -> [u8; FAST_REPLY_LEN] {
        let seed: [u8; FAST_REPLY_LEN] = concat(entropy, &self.fast);
        let mut derivative = [0u8; FAST_KEY_LEN];
        kdf_tor(&seed, &mut derivative);
        concat(&self.fast, &derivative)
    }
}

fn ntor_run(relay: NtorKey, entropy: [u8; KEY_LEN], reply: &[u8]) -> ([u8; NTOR_KEYS_LEN], bool) {
    let (client, onionskin) = NtorClient::start(relay, entropy);
    black_box(onionskin);
    let mut keys = [0u8; NTOR_KEYS_LEN];
    let accepted = client.finish(black_box(reply), &mut keys).is_ok();
    (keys, accepted)
}

fn ntor3_start(relay: Ntor3Key, entropy: [u8; KEY_LEN]) -> (Ntor3Client, Vec<u8>) {
    let mut onionskin = Vec::new();
    let client = Ntor3Client::start(
        relay,
        entropy,
        NTOR3_MESSAGE,
        NTOR3_CIRCUIT_VERIFICATION,
        &mut onionskin,
    )
    .expect("the message fits");
    (client, onionskin)
}

fn ntor3_run(
    relay: Ntor3Key,
    entropy: [u8; KEY_LEN],
    reply: &[u8],
) -> ([u8; NTOR3_KEYS_LEN], bool) {
    let (client, onionskin) = ntor3_start(relay, entropy);
    black_box(onionskin);
    let mut message = Vec::new();
    let mut keys = [0u8; NTOR3_KEYS_LEN];
    let finished = client.finish(black_box(reply), NTOR3_CIRCUIT_VERIFICATION, &mut message);
    let accepted = finished.is_ok();
    if let Ok(mut reader) = finished {
        reader.squeeze(&mut keys);
    }
    black_box(message);
    (keys, accepted)
}

fn fast_run(entropy: [u8; FAST_KEY_LEN], reply: &[u8]) -> ([u8; TOR1_MATERIAL_LEN], bool) {
    let (client, create) = FastClient::start(entropy);
    black_box(create);
    let mut keys = [0u8; TOR1_MATERIAL_LEN];
    let accepted = client.finish(black_box(reply), &mut keys).is_ok();
    (keys, accepted)
}

fn secret_inputs<const S: usize, const R: usize>(
    rng: &mut SplitMix,
    reply: impl Fn(&[u8; S]) -> [u8; R],
) -> [Vec<([u8; S], [u8; R])>; 2] {
    classes(rng.array::<S>(), || rng.array()).map(|class| {
        class
            .into_iter()
            .map(|secret| (secret, reply(&secret)))
            .collect()
    })
}

pub fn secret_pair<const S: usize, const R: usize, const K: usize>(
    tally: &mut Tally,
    rng: &mut SplitMix,
    budget: Budget,
    names: [&str; 3],
    reply: impl Fn(&[u8; S]) -> [u8; R],
    run: impl Fn([u8; S], &[u8]) -> ([u8; K], bool),
) {
    let inputs = secret_inputs(rng, reply);
    let accepted = inputs.iter().flatten().all(|(s, r)| run(*s, r).1);
    assert!(accepted, "the relay's replies are valid");
    let fixed = run(inputs[0][0].0, &inputs[0][0].1).0;
    pair(
        tally,
        rng,
        budget,
        names,
        &inputs,
        |(secret, reply)| run(*secret, reply).0,
        |_, keys| planted_eq(keys, &fixed),
    );
}

pub fn auth_pair<const R: usize, const K: usize>(
    tally: &mut Tally,
    rng: &mut SplitMix,
    budget: Budget,
    names: [&str; 3],
    valid: &[u8; R],
    tag_start: usize,
    run: impl Fn(&[u8]) -> ([u8; K], bool),
) {
    assert!(run(valid).1, "the relay's reply is valid");
    let mut forged = [*valid; 2];
    forged[0][tag_start] ^= 1;
    forged[1][R - 1] ^= 1;
    assert!(
        forged.iter().all(|reply| !run(reply).1),
        "a changed tag is refused"
    );
    let expected = &valid[tag_start..];
    pair(
        tally,
        rng,
        budget,
        names,
        &forged.map(|reply| vec![reply; POOL]),
        |reply| run(reply),
        |reply, _| planted_eq(expected, &reply[tag_start..]),
    );
}

pub fn ntor_secret(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let relay = Relay::new(rng);
    let key = relay.ntor_key();
    secret_pair(
        tally,
        rng,
        budget,
        [
            name,
            "ntor client, planted: fixed vs random secret",
            "ntor client: fixed vs random secret",
        ],
        |secret| relay.ntor_reply(secret),
        |secret, reply| ntor_run(key, secret, reply),
    );
}

pub fn ntor_auth(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let relay = Relay::new(rng);
    let key = relay.ntor_key();
    let secret = rng.array::<KEY_LEN>();
    auth_pair(
        tally,
        rng,
        budget,
        [
            name,
            "ntor client, planted: auth wrong in octet 0 vs 31",
            "ntor client: auth wrong in octet 0 vs 31",
        ],
        &relay.ntor_reply(&secret),
        KEY_LEN,
        |reply| ntor_run(key, secret, reply),
    );
}

pub fn ntor3_secret(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let relay = Relay::new(rng);
    let key = relay.ntor3_key();
    secret_pair(
        tally,
        rng,
        budget,
        [
            name,
            "ntor3 client, planted: fixed vs random secret",
            "ntor3 client: fixed vs random secret",
        ],
        |secret| relay.ntor3_reply(&ntor3_start(key, *secret).1),
        |secret, reply| ntor3_run(key, secret, reply),
    );
}

pub fn ntor3_auth(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let relay = Relay::new(rng);
    let key = relay.ntor3_key();
    let secret = rng.array::<KEY_LEN>();
    auth_pair(
        tally,
        rng,
        budget,
        [
            name,
            "ntor3 client, planted: auth wrong in octet 0 vs 31",
            "ntor3 client: auth wrong in octet 0 vs 31",
        ],
        &relay.ntor3_reply(&ntor3_start(key, secret).1),
        KEY_LEN,
        |reply| ntor3_run(key, secret, reply),
    );
}

pub fn fast_secret(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let relay = Relay::new(rng);
    secret_pair(
        tally,
        rng,
        budget,
        [
            name,
            "CREATE_FAST client, planted: fixed vs random secret",
            "CREATE_FAST client: fixed vs random secret",
        ],
        |secret| relay.fast_reply(secret),
        fast_run,
    );
}

pub fn fast_auth(tally: &mut Tally, rng: &mut SplitMix, budget: Budget, name: &str) {
    let relay = Relay::new(rng);
    let secret = rng.array::<FAST_KEY_LEN>();
    auth_pair(
        tally,
        rng,
        budget,
        [
            name,
            "CREATE_FAST client, planted: KH wrong in octet 0 vs 19",
            "CREATE_FAST client: KH wrong in octet 0 vs 19",
        ],
        &relay.fast_reply(&secret),
        FAST_KEY_LEN,
        |reply| fast_run(secret, reply),
    );
}
