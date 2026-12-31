use ct_wipe::Wipe;
use hkdf::Hkdf;
use sha2_hmac::{Hmac, Sha256};
use x25519::ClampedChain;

use crate::crypt::{self, KEY_LEN, STREAM_KEY_LEN};
use crate::lioness;
use crate::rng::Drbg;
use crate::wire::Writer;

pub const HOPS: usize = 4;
const PATH_MAX: usize = 5;
pub const ADDRESS_LEN: usize = 32;
const IDENTIFIER_LEN: usize = 16;
pub const MAC_LEN: usize = 16;
const VERSION: [u8; 3] = [0, 1, 3];
const FORWARD_HOP: u8 = 1;
const FINAL_HOP: u8 = 2;
const HOP_LEN: usize = 1 + VERSION.len() + ADDRESS_LEN + 8 + MAC_LEN;
const ROUTING_LEN: usize = PATH_MAX * HOP_LEN;
const KEYSTREAM_LEN: usize = ROUTING_LEN + HOP_LEN;
const FILLER_LEN: usize = (HOPS - 1) * HOP_LEN;
const FINAL_LEN: usize = ROUTING_LEN - FILLER_LEN;
pub const HEADER_LEN: usize = KEY_LEN + MAC_LEN + ROUTING_LEN;
const ZEROS_LEN: usize = 16;
pub const PAYLOAD_OVERHEAD: usize = ZEROS_LEN + 1;
pub const SEED_LEN: usize = 16;
const EXPANDED_LEN: usize = 288;
const BLINDING_AT: usize = 224;
const EXPAND_INFO: &[u8] =
    b"Dwste mou enan moxlo arketa makru kai ena upomoxlio gia na ton topothetisw kai tha kinisw thn gh.";
const PAYLOAD_SALT: &[u8] = b"sphinx-payload-key-V01-CS01-HKDF:SHA256-SALT";
const PAYLOAD_INFO: &[u8] = b"sphinx-payload-key-V01-CS01-HKDF:SHA256-INFO";

const _: () = assert!(HEADER_LEN == 348);
const _: () = assert!(HOP_LEN == 60);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hop {
    pub address: [u8; ADDRESS_LEN],
    pub key: [u8; KEY_LEN],
}

pub type Route = [Hop; HOPS];
pub type Delays = [u64; HOPS];

struct HopKeys {
    stream: [u8; STREAM_KEY_LEN],
    mac: [u8; MAC_LEN],
    seed: [u8; SEED_LEN],
}

pub struct Seeds([[u8; SEED_LEN]; HOPS]);

impl Seeds {
    pub fn as_array(&self) -> &[[u8; SEED_LEN]; HOPS] {
        &self.0
    }
}

impl Drop for Seeds {
    fn drop(&mut self) {
        for seed in &mut self.0 {
            seed.wipe();
        }
    }
}

impl Drop for HopKeys {
    fn drop(&mut self) {
        self.stream.wipe();
        self.mac.wipe();
        self.seed.wipe();
    }
}

fn expand(shared: &[u8; KEY_LEN], out: &mut [u8; EXPANDED_LEN]) {
    let fits = Hkdf::<Sha256>::new(None, shared)
        .expand(EXPAND_INFO, out)
        .is_ok();
    assert!(fits, "nine hash outputs are below the limit of 255");
}

fn part<const N: usize>(expanded: &[u8; EXPANDED_LEN], at: usize) -> [u8; N] {
    let mut out = [0u8; N];
    let (_, tail) = expanded.split_at(at);
    let (head, _) = tail.split_at(N);
    out.copy_from_slice(head);
    out
}

fn hop_key(chain: &mut ClampedChain, hop: &Hop) -> HopKeys {
    let mut shared = chain.x25519(&hop.key);
    let mut expanded = [0u8; EXPANDED_LEN];
    expand(&shared, &mut expanded);
    let mut blinding = part::<KEY_LEN>(&expanded, BLINDING_AT);
    chain.blind(&blinding);
    let keys = HopKeys {
        stream: part(&expanded, 0),
        mac: part(&expanded, STREAM_KEY_LEN),
        seed: part(&expanded, STREAM_KEY_LEN + MAC_LEN),
    };
    shared.wipe();
    expanded.wipe();
    blinding.wipe();
    keys
}

fn hop_keys(route: &Route, secret: &[u8; KEY_LEN]) -> [HopKeys; HOPS] {
    let mut chain = ClampedChain::new(secret);
    [
        hop_key(&mut chain, &route[0]),
        hop_key(&mut chain, &route[1]),
        hop_key(&mut chain, &route[2]),
        hop_key(&mut chain, &route[3]),
    ]
}

fn xor(to: &mut [u8], from: &[u8]) {
    assert_eq!(to.len(), from.len());
    let mut index = 0;
    // Bound: one turn per byte of `to`, at most KEYSTREAM_LEN.
    while index < to.len() {
        if let (Some(to), Some(from)) = (to.get_mut(index), from.get(index)) {
            *to ^= *from;
        }
        index += 1;
    }
}

fn hmac_sha256(key: &[u8; MAC_LEN], routing: &[u8; ROUTING_LEN]) -> [u8; 32] {
    let mut hmac = Hmac::<Sha256>::new(key);
    hmac.update(routing);
    hmac.finalize()
}

fn mac(key: &[u8; MAC_LEN], routing: &[u8; ROUTING_LEN]) -> [u8; MAC_LEN] {
    let digest = hmac_sha256(key, routing);
    let mut tag = [0u8; MAC_LEN];
    let (head, _) = digest.split_at(MAC_LEN);
    tag.copy_from_slice(head);
    tag
}

fn filler(streams: &[[u8; KEYSTREAM_LEN]; HOPS]) -> [u8; FILLER_LEN] {
    let mut filler = [0u8; FILLER_LEN];
    let mut index = 0;
    // Bound: one turn per hop but the last, HOPS - 1 in all.
    while index < HOPS - 1 {
        if let Some(stream) = streams.get(index) {
            let len = (index + 1) * HOP_LEN;
            let (head, _) = filler.split_at_mut(len);
            let (_, tail) = stream.split_at(KEYSTREAM_LEN - len);
            xor(head, tail);
        }
        index += 1;
    }
    filler
}

fn final_hop(
    drbg: &mut Drbg,
    destination: &[u8; ADDRESS_LEN],
    stream: &[u8; KEYSTREAM_LEN],
    filler: &[u8; FILLER_LEN],
) -> [u8; ROUTING_LEN] {
    let mut routing = [0u8; ROUTING_LEN];
    let (last, tail) = routing.split_at_mut(FINAL_LEN);
    let mut writer = Writer::new(last);
    writer.put(&[FINAL_HOP]);
    writer.put(&VERSION);
    writer.put(destination);
    writer.put(&[0; IDENTIFIER_LEN]);
    drbg.fill(writer.finish());
    let (stream, _) = stream.split_at(FINAL_LEN);
    xor(last, stream);
    tail.copy_from_slice(filler);
    routing
}

fn wrap(
    routing: &mut [u8; ROUTING_LEN],
    next: &[u8; ADDRESS_LEN],
    delay_nanos: u64,
    next_mac: &[u8; MAC_LEN],
    stream: &[u8; KEYSTREAM_LEN],
) {
    routing.copy_within(..ROUTING_LEN - HOP_LEN, HOP_LEN);
    let mut writer = Writer::new(routing);
    writer.put(&[FORWARD_HOP]);
    writer.put(&VERSION);
    writer.put(next);
    writer.put(&delay_nanos.to_be_bytes());
    writer.put(next_mac);
    let (stream, _) = stream.split_at(ROUTING_LEN);
    xor(routing, stream);
}

pub fn header(
    drbg: &mut Drbg,
    route: &Route,
    delays: &Delays,
    destination: &[u8; ADDRESS_LEN],
    out: &mut [u8; HEADER_LEN],
) -> Seeds {
    let mut secret = drbg.array::<KEY_LEN>();
    let keys = hop_keys(route, &secret);
    let mut streams = [[0u8; KEYSTREAM_LEN]; HOPS];
    let mut index = 0;
    // Bound: one turn per hop, HOPS in all.
    while index < HOPS {
        if let (Some(stream), Some(keys)) = (streams.get_mut(index), keys.get(index)) {
            crypt::stream(&keys.stream, stream);
        }
        index += 1;
    }
    let filler = filler(&streams);
    let mut routing = final_hop(drbg, destination, &streams[HOPS - 1], &filler);
    let mut tag = mac(&keys[HOPS - 1].mac, &routing);
    let mut hop = HOPS - 1;
    // Bound: one turn per hop but the last, HOPS - 1 in all.
    while hop > 0 {
        hop -= 1;
        if let (Some(next), Some(stream), Some(keys), Some(delay)) = (
            route.get(hop + 1),
            streams.get(hop),
            keys.get(hop),
            delays.get(hop),
        ) {
            wrap(&mut routing, &next.address, *delay, &tag, stream);
            tag = mac(&keys.mac, &routing);
        }
    }
    let mut writer = Writer::new(out);
    writer.put(&x25519::x25519_base(&secret));
    writer.put(&tag);
    writer.put(&routing);
    secret.wipe();
    let mut index = 0;
    // Bound: one turn per hop, HOPS in all.
    while let Some(stream) = streams.get_mut(index) {
        stream.wipe();
        index += 1;
    }
    Seeds([keys[0].seed, keys[1].seed, keys[2].seed, keys[3].seed])
}

fn payload_key(seed: &[u8; SEED_LEN]) -> lioness::Key {
    let mut key = lioness::Key::zero();
    let fits = Hkdf::<Sha256>::new(Some(PAYLOAD_SALT), seed)
        .expand(PAYLOAD_INFO, key.as_mut())
        .is_ok();
    assert!(fits, "six hash outputs are below the limit of 255");
    key
}

pub fn frame_payload(payload: &mut [u8], message_len: usize) -> &mut [u8] {
    assert!(message_len + PAYLOAD_OVERHEAD <= payload.len());
    let (zeros, rest) = payload.split_at_mut(ZEROS_LEN);
    zeros.fill(0);
    let (message, tail) = rest.split_at_mut(message_len);
    if let Some((marker, padding)) = tail.split_first_mut() {
        *marker = 1;
        padding.fill(0);
    }
    message
}

pub fn seal_payload(seeds: &Seeds, payload: &mut [u8]) {
    for seed in seeds.0.iter().rev() {
        lioness::encrypt(&payload_key(seed), payload);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;

pub fn open_payload(payload: &[u8]) -> Result<&[u8], Malformed> {
    let (zeros, rest) = payload.split_at_checked(ZEROS_LEN).ok_or(Malformed)?;
    if zeros.iter().any(|byte| *byte != 0) {
        return Err(Malformed);
    }
    unpad(rest).ok_or(Malformed)
}

pub fn unpad(bytes: &[u8]) -> Option<&[u8]> {
    let mut end = bytes.len();
    // Bound: one turn per trailing zero of `bytes`.
    while end > 0 && byte_at(bytes, end - 1) == 0 {
        end -= 1;
    }
    let marker = end.checked_sub(1)?;
    if byte_at(bytes, marker) == 1 {
        bytes.get(..marker)
    } else {
        None
    }
}

fn byte_at(bytes: &[u8], at: usize) -> u8 {
    match bytes.get(at) {
        Some(&byte) => byte,
        None => 0,
    }
}
