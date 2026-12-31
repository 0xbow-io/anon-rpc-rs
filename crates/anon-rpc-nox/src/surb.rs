use alloc::vec::Vec;

use ct_wipe::Wipe;

use crate::lioness::{self, LionessKeys, MIN_BODY_LEN};
use crate::primitives::{KEY_LEN, blake3_derive_key, blake3_keyed, ct_eq};
use crate::rng::Entropy;
use crate::sphinx::{
    BODY_LEN, DELIVERY_ID_LEN, FinalFill, HEADER_LEN, HOPS_MAX, Header, Hop, SphinxError,
    build_header, delivery_id, derive_keys,
};

pub const MARKER: [u8; 16] = *b"nox:surb:v2\0\0\0\0\0";
pub const TAG_LEN: usize = 16;
pub const KEYS_LEN: usize = 4 * KEY_LEN;
pub const PAD_MARKER: u8 = 0x80;
pub const MESSAGE_MAX: usize = BODY_LEN - TAG_LEN - 1;
const REPLY_TAG_CONTEXT: &str = "nox surb v2 reply mac";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SurbError {
    BodyLength,
    Padding,
    Tag,
}

pub struct Surb {
    pub header: Header,
    pub first_hop: Vec<u8>,
    pub payload_keys: LionessKeys,
}

impl Surb {
    pub fn encoded_len(&self) -> usize {
        encoded_len(self.first_hop.len())
    }

    pub fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&MARKER);
        let mut head = [0u8; HEADER_LEN];
        self.header.write(&mut head);
        let (fixed, nonce) = head.split_at(HEADER_LEN - 8);
        out.extend_from_slice(fixed);
        let mut word = [0u8; 8];
        word.copy_from_slice(nonce);
        out.extend_from_slice(&u64::from_be_bytes(word).to_le_bytes());
        let len = self.first_hop.len() as u64;
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&self.first_hop);
        let mut keys = self.payload_keys.to_bytes();
        out.extend_from_slice(&keys);
        keys.wipe();
    }
}

pub const fn encoded_len(first_hop_len: usize) -> usize {
    MARKER.len() + HEADER_LEN + 8 + first_hop_len + KEYS_LEN
}

pub struct Recovery {
    pub delivery_id: [u8; DELIVERY_ID_LEN],
    layers: Vec<LionessKeys>,
    payload: LionessKeys,
}

pub fn new_v2(
    path: &[Hop<'_>],
    difficulty: u32,
    entropy: &mut dyn Entropy,
) -> Result<(Surb, Recovery), SphinxError> {
    new_v2_filled(path, difficulty, entropy, FinalFill::Random)
}

pub fn new_v2_filled(
    path: &[Hop<'_>],
    difficulty: u32,
    entropy: &mut dyn Entropy,
    fill: FinalFill,
) -> Result<(Surb, Recovery), SphinxError> {
    #[cfg(feature = "sim")]
    assert!(ecc_field::dit::holds());
    let first_hop = path.first().ok_or(SphinxError::EmptyPath)?;
    if first_hop.address.is_empty() {
        return Err(SphinxError::AddressEmpty);
    }
    let mut built = build_header(path, true, fill, entropy, None)?;
    let mut layers = Vec::new();
    // Bound: `build_header` checked the path against `HOPS_MAX`.
    for hop in (0..built.secrets.len().min(HOPS_MAX)).rev() {
        if let Some(shared) = built.secrets.get(hop) {
            layers.push(LionessKeys::from_pi(&derive_keys(shared).pi));
        }
    }
    let mut pi = [0u8; KEY_LEN];
    entropy.fill(&mut pi);
    let payload = LionessKeys::from_pi(&pi);
    pi.wipe();
    built.header.solve(difficulty)?;
    let id = delivery_id(built.secrets.last().ok_or(SphinxError::EmptyPath)?);
    let surb = Surb {
        header: built.header,
        first_hop: first_hop.address.to_vec(),
        payload_keys: payload.clone(),
    };
    let recovery = Recovery {
        delivery_id: id,
        layers,
        payload,
    };
    Ok((surb, recovery))
}

fn reply_tag(keys: &LionessKeys, message: &[u8]) -> [u8; TAG_LEN] {
    let mut material = keys.to_bytes();
    let mut key = blake3_derive_key(REPLY_TAG_CONTEXT, &material);
    material.wipe();
    let mut full = blake3_keyed(&key, message);
    key.wipe();
    let mut tag = [0u8; TAG_LEN];
    tag.copy_from_slice(&full[..TAG_LEN]);
    full.wipe();
    tag
}

fn unpadded_len(body: &[u8]) -> Option<usize> {
    let mut marker = usize::MAX;
    let mut dirty = 0u8;
    let mut at = 0;
    // Bound: one turn for each byte of `body`.
    while at < body.len() {
        let mut byte = 0;
        if let Some(found) = body.get(at) {
            byte = *found;
        }
        let is_marker = u8::from(byte == PAD_MARKER);
        let mask = 0u8.wrapping_sub(is_marker);
        let wide = usize::from(is_marker).wrapping_neg();
        marker = (at & wide) | (marker & !wide);
        dirty = (dirty & !mask) | ((u8::from(byte != 0)) & !mask);
        at += 1;
    }
    (marker != usize::MAX && dirty == 0).then_some(marker)
}

impl Recovery {
    pub fn open(&self, body: &mut [u8]) -> Result<usize, SurbError> {
        #[cfg(feature = "sim")]
        assert!(ecc_field::dit::holds());
        if body.len() < MIN_BODY_LEN {
            return Err(SurbError::BodyLength);
        }
        for keys in &self.layers {
            lioness::encrypt(keys, body).map_err(|_| SurbError::BodyLength)?;
        }
        lioness::decrypt(&self.payload, body).map_err(|_| SurbError::BodyLength)?;
        let padded = unpadded_len(body).ok_or(SurbError::Padding)?;
        let message_len = padded.checked_sub(TAG_LEN).ok_or(SurbError::Tag)?;
        let (message, rest) = body.split_at(message_len);
        let tag = rest.get(..TAG_LEN).ok_or(SurbError::Tag)?;
        if !ct_eq(&reply_tag(&self.payload, message), tag) {
            return Err(SurbError::Tag);
        }
        Ok(message_len)
    }

    pub fn hops(&self) -> usize {
        self.layers.len()
    }
}

#[cfg(feature = "node")]
pub mod node {
    use alloc::vec;
    use alloc::vec::Vec;

    use super::{KEYS_LEN, MARKER, MESSAGE_MAX, PAD_MARKER, Surb, SurbError, TAG_LEN, reply_tag};
    use crate::lioness::{self, LionessKeys};
    use crate::sphinx::{HEADER_LEN, Header, PACKET_LEN};

    impl Surb {
        pub fn seal(&self, message: &[u8]) -> Result<Vec<u8>, SurbError> {
            if message.len() > MESSAGE_MAX {
                return Err(SurbError::BodyLength);
            }
            let mut packet = vec![0u8; PACKET_LEN];
            let (head, body) = packet.split_at_mut(HEADER_LEN);
            let head: &mut [u8; HEADER_LEN] = head.try_into().map_err(|_| SurbError::BodyLength)?;
            self.header.write(head);
            let (text, rest) = body.split_at_mut(message.len());
            text.copy_from_slice(message);
            let (tag, rest) = rest.split_at_mut(TAG_LEN);
            tag.copy_from_slice(&reply_tag(&self.payload_keys, message));
            if let Some(marker) = rest.first_mut() {
                *marker = PAD_MARKER;
            }
            lioness::encrypt(&self.payload_keys, body).map_err(|_| SurbError::BodyLength)?;
            Ok(packet)
        }

        pub fn decode(bytes: &[u8]) -> Option<(Surb, usize)> {
            let marker = bytes.get(..MARKER.len())?;
            if marker != MARKER {
                return None;
            }
            let mut head = [0u8; HEADER_LEN];
            let fixed = bytes.get(MARKER.len()..MARKER.len() + HEADER_LEN - 8)?;
            head.get_mut(..HEADER_LEN - 8)?.copy_from_slice(fixed);
            let at = MARKER.len() + HEADER_LEN - 8;
            let nonce = u64::from_le_bytes(bytes.get(at..at + 8)?.try_into().ok()?);
            head.get_mut(HEADER_LEN - 8..)?
                .copy_from_slice(&nonce.to_be_bytes());
            let at = at + 8;
            let len = u64::from_le_bytes(bytes.get(at..at + 8)?.try_into().ok()?);
            let len = usize::try_from(len).ok()?;
            let at = at + 8;
            let first_hop = bytes.get(at..at.checked_add(len)?)?;
            core::str::from_utf8(first_hop).ok()?;
            let first_hop = first_hop.to_vec();
            let at = at + len;
            let keys: &[u8; KEYS_LEN] = bytes.get(at..at + KEYS_LEN)?.try_into().ok()?;
            let surb = Surb {
                header: Header::read(&head),
                first_hop,
                payload_keys: LionessKeys::from_bytes(keys),
            };
            Some((surb, at + KEYS_LEN))
        }
    }
}
