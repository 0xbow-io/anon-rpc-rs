use aes_gcm::ctr::Aes256Ctr;
use ct_choice::CtEq;
use ecc_field::dit;
use keccak_kmac::{Domain, SHA3_256_RATE, State, keccak_f1600};

use crate::cell::CELL_BODY_LEN;
use crate::crypt::{BINDING_LEN, Body, DigestTag, SENDME_TAG_LEN};

pub const KEY_LEN: usize = 32;
pub const DIGEST_LEN: usize = 32;
pub const MATERIAL_LEN: usize = 2 * DIGEST_LEN + 2 * KEY_LEN + BINDING_LEN;

const RECOGNIZED_START: usize = 1;
const RECOGNIZED_END: usize = 3;
const DIGEST_START: usize = 5;
const DIGEST_END: usize = 9;
const IV: [u8; 16] = [0; 16];

const _: () = assert!(MATERIAL_LEN == 148);
const _: () = assert!(SENDME_TAG_LEN <= DIGEST_LEN);
const LANE_LEN: usize = 8;

const _: () = assert!(DIGEST_END < CELL_BODY_LEN);
const _: () = assert!(SHA3_256_RATE.is_multiple_of(LANE_LEN));
const _: () = assert!(DIGEST_LEN.is_multiple_of(LANE_LEN));
const _: () = assert!(DIGEST_LEN < SHA3_256_RATE);

#[derive(Clone)]
struct RunningSha3 {
    lanes: State,
    pos: usize,
}

impl RunningSha3 {
    fn new(seed: &[u8]) -> Self {
        let mut running = Self {
            lanes: [0; keccak_kmac::LANES],
            pos: 0,
        };
        running.update(seed);
        running
    }

    fn update(&mut self, data: &[u8]) {
        let mut rest = data;
        // Bound: each turn absorbs at least one byte, since `pos` stays below the rate.
        while !rest.is_empty() {
            assert!(self.pos < SHA3_256_RATE);
            let take = (SHA3_256_RATE - self.pos).min(rest.len());
            let (now, later) = rest.split_at(take);
            xor_into(&mut self.lanes, self.pos, now);
            self.pos += take;
            if self.pos == SHA3_256_RATE {
                keccak_f1600(&mut self.lanes);
                self.pos = 0;
            }
            rest = later;
        }
    }

    fn skip(&mut self, zeros: usize) {
        assert!(zeros < SHA3_256_RATE);
        self.pos += zeros;
        if self.pos >= SHA3_256_RATE {
            keccak_f1600(&mut self.lanes);
            self.pos -= SHA3_256_RATE;
        }
    }

    fn digest(&self) -> [u8; DIGEST_LEN] {
        assert!(self.pos < SHA3_256_RATE);
        let mut lanes = self.lanes;
        xor_byte(&mut lanes, self.pos, Domain::SHA3.byte());
        xor_byte(&mut lanes, SHA3_256_RATE - 1, 0x80);
        keccak_f1600(&mut lanes);
        let mut out = [0u8; DIGEST_LEN];
        let mut index = 0;
        // Bound: DIGEST_LEN / LANE_LEN lanes.
        while index < DIGEST_LEN / LANE_LEN {
            if let (Some(chunk), Some(lane)) = (
                out.get_mut(index * LANE_LEN..(index + 1) * LANE_LEN),
                lanes.get(index),
            ) {
                chunk.copy_from_slice(&lane.to_le_bytes());
            }
            index += 1;
        }
        out
    }
}

fn xor_byte(lanes: &mut State, at: usize, byte: u8) {
    if let Some(lane) = lanes.get_mut(at / LANE_LEN) {
        *lane ^= u64::from(byte) << (8 * (at % LANE_LEN));
    }
}

fn xor_words(lanes: &mut [u64], words: &[[u8; LANE_LEN]]) {
    let mut index = 0;
    // Bound: `index` counts up to the shorter of the two.
    while let Some(lane) = lanes.get_mut(index) {
        let Some(word) = words.get(index) else {
            break;
        };
        *lane ^= u64::from_le_bytes(*word);
        index += 1;
    }
}

fn xor_into(lanes: &mut State, offset: usize, bytes: &[u8]) {
    let lead = ((LANE_LEN - offset % LANE_LEN) % LANE_LEN).min(bytes.len());
    let (head, rest) = bytes.split_at(lead);
    let mut at = offset;
    for byte in head {
        xor_byte(lanes, at, *byte);
        at += 1;
    }
    let (words, tail) = rest.as_chunks::<LANE_LEN>();
    let end = lanes.len();
    if let Some(lanes) = lanes.get_mut(at / LANE_LEN..end) {
        xor_words(lanes, words);
    }
    at += LANE_LEN * words.len();
    for byte in tail {
        xor_byte(lanes, at, *byte);
        at += 1;
    }
}

struct Direction {
    cipher: Aes256Ctr,
    digest: RunningSha3,
}

impl Direction {
    fn new(seed: &[u8], key: &[u8; KEY_LEN]) -> Self {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        let digest = RunningSha3::new(seed);
        let cipher = Aes256Ctr::new(key, &IV);
        Self { cipher, digest }
    }

    fn set_digest(&mut self, body: &mut Body) -> DigestTag {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        if let Some(field) = body.get_mut(RECOGNIZED_START..RECOGNIZED_END) {
            field.fill(0);
        }
        if let Some(field) = body.get_mut(DIGEST_START..DIGEST_END) {
            field.fill(0);
        }
        self.digest.update(body);
        let digest = self.digest.digest();
        if let (Some(field), Some(head)) = (
            body.get_mut(DIGEST_START..DIGEST_END),
            digest.get(..DIGEST_END - DIGEST_START),
        ) {
            field.copy_from_slice(head);
        }
        sendme_tag(&digest)
    }

    fn recognize(&mut self, body: &Body) -> Option<DigestTag> {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        let recognized = body.get(RECOGNIZED_START..RECOGNIZED_END)?;
        if recognized != [0, 0] {
            return None;
        }
        let (head, rest) = body.split_at(DIGEST_START);
        let (claimed, tail) = rest.split_at(DIGEST_END - DIGEST_START);
        let before = self.digest.clone();
        self.digest.update(head);
        self.digest.skip(claimed.len());
        self.digest.update(tail);
        let digest = self.digest.digest();
        let computed = digest.get(..claimed.len())?;
        if claimed.ct_eq(computed).to_bool() {
            Some(sendme_tag(&digest))
        } else {
            self.digest = before;
            None
        }
    }
}

fn sendme_tag(digest: &[u8; DIGEST_LEN]) -> DigestTag {
    let mut tag = [0u8; SENDME_TAG_LEN];
    if let Some(head) = digest.get(..SENDME_TAG_LEN) {
        tag.copy_from_slice(head);
    }
    tag
}

pub struct HsLayer {
    forward: Direction,
    backward: Direction,
}

impl HsLayer {
    pub fn new(material: &[u8; MATERIAL_LEN]) -> (Self, [u8; BINDING_LEN]) {
        let _dit = dit::Guard::set();
        let (df, rest) = material.split_at(DIGEST_LEN);
        let (db, rest) = rest.split_at(DIGEST_LEN);
        let (kf, rest) = rest.split_at(KEY_LEN);
        let (kb, binding) = rest.split_at(KEY_LEN);
        let mut forward_key = [0u8; KEY_LEN];
        forward_key.copy_from_slice(kf);
        let mut backward_key = [0u8; KEY_LEN];
        backward_key.copy_from_slice(kb);
        let mut binding_out = [0u8; BINDING_LEN];
        binding_out.copy_from_slice(binding);
        let layer = Self {
            forward: Direction::new(df, &forward_key),
            backward: Direction::new(db, &backward_key),
        };
        forward_key.fill(0);
        backward_key.fill(0);
        (layer, binding_out)
    }

    pub fn originate(&mut self, body: &mut Body) -> DigestTag {
        let _dit = dit::Guard::set();
        let tag = self.forward.set_digest(body);
        self.forward.cipher.apply(body);
        tag
    }

    pub fn decrypt(&mut self, body: &mut Body) -> Option<DigestTag> {
        let _dit = dit::Guard::set();
        self.backward.cipher.apply(body);
        self.backward.recognize(body)
    }

    pub(crate) fn set_digest(&mut self, body: &mut Body) -> DigestTag {
        self.forward.set_digest(body)
    }

    pub(crate) fn apply_forward(&mut self, body: &mut Body) {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        self.forward.cipher.apply(body);
    }

    pub(crate) fn apply_backward(&mut self, body: &mut Body) {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        self.backward.cipher.apply(body);
    }

    pub(crate) fn recognize(&mut self, body: &Body) -> Option<DigestTag> {
        self.backward.recognize(body)
    }
}
