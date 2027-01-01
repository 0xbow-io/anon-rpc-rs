use alloc::vec;
use alloc::vec::Vec;

use ct_wipe::Wipe;
use curve25519::{Scalar, scalar};

use crate::lioness::{self, LionessKeys};
use crate::primitives::{
    KEY_LEN, STREAM_NONCE_LEN, blake3_derive_key, chacha20_xor, hmac_sha256, sha256_public,
    sha256_two,
};
use crate::rng::Entropy;

pub const PACKET_LEN: usize = 32_768;
pub const ROUTING_LEN: usize = 400;
pub const MAC_LEN: usize = 32;
pub const NONCE_LEN: usize = 8;
pub const HEADER_LEN: usize = KEY_LEN + ROUTING_LEN + MAC_LEN + NONCE_LEN;
pub const BODY_LEN: usize = PACKET_LEN - HEADER_LEN;
pub const PAYLOAD_MAX: usize = 31_716;
pub const SHIFT: usize = 128;
pub const HOPS_MAX: usize = ROUTING_LEN / SHIFT + 1;
pub const RELAY_FLAG_AT: usize = SHIFT - 1;
pub const FINAL_FLAG_AT: usize = 1;
pub const ADDRESS_AT: usize = 2 + MAC_LEN;
pub const RELAY_ADDRESS_MAX: usize = SHIFT - ADDRESS_AT;
pub const FLAGGED_ADDRESS_MAX: usize = RELAY_FLAG_AT - ADDRESS_AT;
pub const FINAL_PADDING_AT: usize = FINAL_FLAG_AT + 1;
pub const REPLY_V2_FLAG: u8 = 0x02;
pub const HOP_RELAY: u8 = 0x00;
pub const HOP_FINAL: u8 = 0x01;
pub const DIFFICULTY_MAX: u32 = 16;
pub const DELIVERY_ID_LEN: usize = 16;
const WIDE_LEN: usize = 64;
const EXTENDED_LEN: usize = ROUTING_LEN + SHIFT;
const ZERO_NONCE: [u8; STREAM_NONCE_LEN] = [0; STREAM_NONCE_LEN];
const POW_PREFIX_LEN: usize = HEADER_LEN - NONCE_LEN;
pub(crate) const DELIVERY_ID_CONTEXT: &str = "nox surb v2 delivery id";

const _: () = assert!(HEADER_LEN == 472);
const _: () = assert!(BODY_LEN == 32_296);
const _: () = assert!(PAYLOAD_MAX < BODY_LEN);
const _: () = assert!(HOPS_MAX == 4);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SphinxError {
    EmptyPath,
    PathTooLong,
    AddressEmpty,
    AddressTooLong,
    PayloadTooLong,
    DifficultyTooHigh,
    PacketLength,
    MacMismatch,
    BadAddress,
}

#[derive(Clone, Copy, Debug)]
pub struct Hop<'a> {
    pub key: &'a [u8; KEY_LEN],
    pub address: &'a [u8],
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Header {
    pub ephemeral: [u8; KEY_LEN],
    pub routing: [u8; ROUTING_LEN],
    pub mac: [u8; MAC_LEN],
    pub nonce: u64,
}

impl Header {
    pub fn write(&self, out: &mut [u8; HEADER_LEN]) {
        let (ephemeral, rest) = out.split_at_mut(KEY_LEN);
        let (routing, rest) = rest.split_at_mut(ROUTING_LEN);
        let (mac, nonce) = rest.split_at_mut(MAC_LEN);
        ephemeral.copy_from_slice(&self.ephemeral);
        routing.copy_from_slice(&self.routing);
        mac.copy_from_slice(&self.mac);
        nonce.copy_from_slice(&self.nonce.to_be_bytes());
    }

    pub fn read(bytes: &[u8; HEADER_LEN]) -> Header {
        let mut header = Header {
            ephemeral: [0; KEY_LEN],
            routing: [0; ROUTING_LEN],
            mac: [0; MAC_LEN],
            nonce: 0,
        };
        let (ephemeral, rest) = bytes.split_at(KEY_LEN);
        let (routing, rest) = rest.split_at(ROUTING_LEN);
        let (mac, nonce) = rest.split_at(MAC_LEN);
        header.ephemeral.copy_from_slice(ephemeral);
        header.routing.copy_from_slice(routing);
        header.mac.copy_from_slice(mac);
        let mut word = [0u8; NONCE_LEN];
        word.copy_from_slice(nonce);
        header.nonce = u64::from_be_bytes(word);
        header
    }

    fn pow_prefix(&self) -> [u8; POW_PREFIX_LEN] {
        let mut prefix = [0u8; POW_PREFIX_LEN];
        let (ephemeral, rest) = prefix.split_at_mut(KEY_LEN);
        let (routing, mac) = rest.split_at_mut(ROUTING_LEN);
        ephemeral.copy_from_slice(&self.ephemeral);
        routing.copy_from_slice(&self.routing);
        mac.copy_from_slice(&self.mac);
        prefix
    }

    pub fn meets(&self, difficulty: u32) -> bool {
        difficulty == 0
            || leading_zeros(&Self::pow_hash(self.nonce, &self.pow_prefix())) >= difficulty
    }

    fn pow_hash(nonce: u64, prefix: &[u8; POW_PREFIX_LEN]) -> [u8; KEY_LEN] {
        sha256_public(&[prefix, &nonce.to_be_bytes()])
    }

    pub fn solve(&mut self, difficulty: u32) -> Result<(), SphinxError> {
        if difficulty > DIFFICULTY_MAX {
            return Err(SphinxError::DifficultyTooHigh);
        }
        if difficulty == 0 {
            return Ok(());
        }
        let prefix = self.pow_prefix();
        let tries_max = 1u64 << (difficulty + 16);
        let mut nonce = self.nonce;
        // Bound: `tries_max` nonces, 2^16 times the expected count for this difficulty.
        for _ in 0..tries_max {
            if leading_zeros(&Self::pow_hash(nonce, &prefix)) >= difficulty {
                self.nonce = nonce;
                return Ok(());
            }
            nonce = nonce.wrapping_add(1);
        }
        Err(SphinxError::DifficultyTooHigh)
    }
}

pub fn leading_zeros(hash: &[u8; KEY_LEN]) -> u32 {
    let mut zeros = 0;
    for byte in hash {
        zeros += byte.leading_zeros();
        if *byte != 0 {
            break;
        }
    }
    zeros
}

pub(crate) struct HopKeys {
    pub rho: [u8; KEY_LEN],
    pub mu: [u8; KEY_LEN],
    pub pi: [u8; KEY_LEN],
    pub blind: Scalar,
}

impl Drop for HopKeys {
    fn drop(&mut self) {
        self.rho.wipe();
        self.mu.wipe();
        self.pi.wipe();
        self.blind.wipe();
    }
}

pub(crate) fn derive_keys(shared: &[u8; KEY_LEN]) -> HopKeys {
    let mut blind = sha256_two(b"blind", shared);
    let keys = HopKeys {
        rho: sha256_two(b"rho", shared),
        mu: sha256_two(b"mu", shared),
        pi: sha256_two(b"pi", shared),
        blind: scalar::from_bytes_reduced(&blind),
    };
    blind.wipe();
    keys
}

pub(crate) fn delivery_id(shared: &[u8; KEY_LEN]) -> [u8; DELIVERY_ID_LEN] {
    let mut key = blake3_derive_key(DELIVERY_ID_CONTEXT, shared);
    let mut id = [0u8; DELIVERY_ID_LEN];
    id.copy_from_slice(&key[..DELIVERY_ID_LEN]);
    key.wipe();
    id
}

pub(crate) struct Secrets {
    shared: [[u8; KEY_LEN]; HOPS_MAX],
    len: usize,
}

impl Secrets {
    pub fn get(&self, hop: usize) -> Option<&[u8; KEY_LEN]> {
        self.shared.get(..self.len)?.get(hop)
    }

    pub fn last(&self) -> Option<&[u8; KEY_LEN]> {
        self.get(self.len.checked_sub(1)?)
    }

    pub fn len(&self) -> usize {
        self.len
    }
}

impl Drop for Secrets {
    fn drop(&mut self) {
        self.shared.wipe();
    }
}

pub(crate) fn check_path(path: &[Hop<'_>], v2: bool) -> Result<(), SphinxError> {
    if path.is_empty() {
        return Err(SphinxError::EmptyPath);
    }
    if path.len() > HOPS_MAX {
        return Err(SphinxError::PathTooLong);
    }
    let max = if v2 {
        FLAGGED_ADDRESS_MAX
    } else {
        RELAY_ADDRESS_MAX
    };
    for hop in path.iter().skip(1) {
        if hop.address.is_empty() {
            return Err(SphinxError::AddressEmpty);
        }
        if hop.address.len() > max {
            return Err(SphinxError::AddressTooLong);
        }
    }
    Ok(())
}

fn shared_secrets(path: &[Hop<'_>], entropy: &mut dyn Entropy) -> ([u8; KEY_LEN], Secrets) {
    #[cfg(feature = "sim")]
    assert!(ecc_field::dit::holds());
    let mut wide = [0u8; WIDE_LEN];
    entropy.fill(&mut wide);
    let first = scalar::from_wide_bytes(&wide);
    wide.wipe();
    let ephemeral = x25519::x25519_base_unclamped(&first);
    let mut secrets = Secrets {
        shared: [[0; KEY_LEN]; HOPS_MAX],
        len: 0,
    };
    let mut current = first;
    for (slot, hop) in secrets.shared.iter_mut().zip(path) {
        *slot = x25519::x25519_unclamped(&current, hop.key);
        let keys = derive_keys(slot);
        current = current.mul(&keys.blind);
        secrets.len += 1;
    }
    current.wipe();
    (ephemeral, secrets)
}

fn filler(secrets: &Secrets) -> ([u8; ROUTING_LEN], usize) {
    let mut filler = [0u8; ROUTING_LEN];
    let mut len = 0;
    let relays = secrets.len().saturating_sub(1);
    let mut hop = 0;
    // Bound: one turn for each relay of at most `HOPS_MAX` hops.
    while hop < relays {
        let Some(shared) = secrets.get(hop) else {
            break;
        };
        let mut stream = [0u8; EXTENDED_LEN];
        chacha20_xor(&derive_keys(shared).rho, &ZERO_NONCE, &mut stream);
        let start = ROUTING_LEN - len;
        xor_into(filler.get_mut(..len), stream.get(start..ROUTING_LEN));
        let grown = len + SHIFT;
        let tail = stream.get(ROUTING_LEN..);
        copy_into(filler.get_mut(len..grown), tail);
        len = grown;
        stream.wipe();
        hop += 1;
    }
    if let (true, Some(last)) = (len > 0, secrets.last()) {
        let mut stream = [0u8; ROUTING_LEN];
        chacha20_xor(&derive_keys(last).rho, &ZERO_NONCE, &mut stream);
        xor_into(filler.get_mut(..len), stream.get(ROUTING_LEN - len..));
        stream.wipe();
    }
    (filler, len)
}

fn xor_into(target: Option<&mut [u8]>, source: Option<&[u8]>) {
    if let (Some(target), Some(source)) = (target, source) {
        let mut at = 0;
        // Bound: one turn for each byte of the shorter of the two.
        while at < target.len() && at < source.len() {
            if let (Some(t), Some(s)) = (target.get_mut(at), source.get(at)) {
                *t ^= s;
            }
            at += 1;
        }
    }
}

fn copy_into(target: Option<&mut [u8]>, source: Option<&[u8]>) {
    if let (Some(target), Some(source)) = (target, source)
        && target.len() == source.len()
    {
        target.copy_from_slice(source);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FinalFill {
    Random,
    Zero,
}

fn final_routing<E: Entropy + ?Sized>(
    filler: &[u8],
    v2: bool,
    fill: FinalFill,
    entropy: &mut E,
) -> [u8; ROUTING_LEN] {
    let mut routing = [0u8; ROUTING_LEN];
    routing[0] = HOP_FINAL;
    if v2 {
        routing[FINAL_FLAG_AT] = REPLY_V2_FLAG;
    }
    let filler_start = ROUTING_LEN - filler.len();
    if fill == FinalFill::Random
        && filler_start > FINAL_PADDING_AT
        && let Some(padding) = routing.get_mut(FINAL_PADDING_AT..filler_start)
    {
        entropy.fill(padding);
    }
    copy_into(routing.get_mut(filler_start..ROUTING_LEN), Some(filler));
    routing
}

fn relay_routing(
    next: &[u8],
    next_mac: &[u8; MAC_LEN],
    below: &[u8; ROUTING_LEN],
    v2: bool,
) -> Result<[u8; ROUTING_LEN], SphinxError> {
    let mut routing = [0u8; ROUTING_LEN];
    routing[0] = HOP_RELAY;
    routing[1] = u8::try_from(next.len()).map_err(|_| SphinxError::AddressTooLong)?;
    routing[2..ADDRESS_AT].copy_from_slice(next_mac);
    let end = ADDRESS_AT + next.len();
    match routing.get_mut(ADDRESS_AT..end) {
        Some(address) => address.copy_from_slice(next),
        None => return Err(SphinxError::AddressTooLong),
    }
    if v2 {
        routing[RELAY_FLAG_AT] = REPLY_V2_FLAG;
    }
    routing[SHIFT..].copy_from_slice(&below[..ROUTING_LEN - SHIFT]);
    Ok(routing)
}

pub(crate) struct Built {
    pub header: Header,
    pub secrets: Secrets,
}

pub(crate) fn build_header(
    path: &[Hop<'_>],
    v2: bool,
    fill: FinalFill,
    entropy: &mut dyn Entropy,
    mut body: Option<&mut [u8]>,
) -> Result<Built, SphinxError> {
    check_path(path, v2)?;
    let (ephemeral, secrets) = shared_secrets(path, entropy);
    let (filler, filler_len) = filler(&secrets);
    let mut routing = [0u8; ROUTING_LEN];
    let mut mac = [0u8; MAC_LEN];
    for hop in (0..secrets.len()).rev() {
        let Some(shared) = secrets.get(hop) else {
            break;
        };
        let keys = derive_keys(shared);
        if let Some(body) = body.as_deref_mut() {
            let lioness = LionessKeys::from_pi(&keys.pi);
            lioness::encrypt(&lioness, body).map_err(|_| SphinxError::PacketLength)?;
        }
        let mut layer = if hop + 1 == secrets.len() {
            final_routing(
                filler.get(..filler_len).unwrap_or_default(),
                v2,
                fill,
                entropy,
            )
        } else {
            let next = path.get(hop + 1).ok_or(SphinxError::EmptyPath)?;
            relay_routing(next.address, &mac, &routing, v2)?
        };
        chacha20_xor(&keys.rho, &ZERO_NONCE, &mut layer);
        mac = hmac_sha256(&keys.mu, &layer);
        routing = layer;
    }
    let header = Header {
        ephemeral,
        routing,
        mac,
        nonce: 0,
    };
    Ok(Built { header, secrets })
}

pub fn build_forward(
    path: &[Hop<'_>],
    payload: &[u8],
    difficulty: u32,
    entropy: &mut dyn Entropy,
) -> Result<Vec<u8>, SphinxError> {
    build_forward_filled(path, payload, difficulty, entropy, FinalFill::Random)
}

pub fn build_forward_filled(
    path: &[Hop<'_>],
    payload: &[u8],
    difficulty: u32,
    entropy: &mut dyn Entropy,
    fill: FinalFill,
) -> Result<Vec<u8>, SphinxError> {
    #[cfg(feature = "sim")]
    assert!(ecc_field::dit::holds());
    if payload.len() > BODY_LEN {
        return Err(SphinxError::PayloadTooLong);
    }
    if difficulty > DIFFICULTY_MAX {
        return Err(SphinxError::DifficultyTooHigh);
    }
    let mut packet = vec![0u8; PACKET_LEN];
    let (head, body) = packet.split_at_mut(HEADER_LEN);
    copy_into(body.get_mut(..payload.len()), Some(payload));
    let mut built = build_header(path, false, fill, entropy, Some(body))?;
    built.header.solve(difficulty)?;
    let head: &mut [u8; HEADER_LEN] = head.try_into().map_err(|_| SphinxError::PacketLength)?;
    built.header.write(head);
    Ok(packet)
}

#[cfg(feature = "node")]
pub mod node {
    use alloc::vec::Vec;

    use ct_wipe::Wipe;

    use super::{
        ADDRESS_AT, DELIVERY_ID_LEN, EXTENDED_LEN, FINAL_FLAG_AT, HEADER_LEN, HOP_FINAL, HOP_RELAY,
        Header, KEY_LEN, MAC_LEN, PACKET_LEN, RELAY_FLAG_AT, REPLY_V2_FLAG, ROUTING_LEN, SHIFT,
        SphinxError, ZERO_NONCE, delivery_id, derive_keys,
    };
    use crate::lioness::{self, LionessKeys};
    use crate::primitives::{chacha20_xor, ct_eq, hmac_sha256};

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Peeled {
        Relay {
            next: Vec<u8>,
            v2: bool,
        },
        Final {
            v2: bool,
            delivery_id: [u8; DELIVERY_ID_LEN],
        },
    }

    pub fn peel(secret: &[u8; KEY_LEN], packet: &mut [u8]) -> Result<Peeled, SphinxError> {
        if packet.len() != PACKET_LEN {
            return Err(SphinxError::PacketLength);
        }
        let (head, body) = packet.split_at_mut(HEADER_LEN);
        let head: &mut [u8; HEADER_LEN] = head.try_into().map_err(|_| SphinxError::PacketLength)?;
        let header = Header::read(head);
        let mut shared = x25519::x25519(secret, &header.ephemeral);
        let keys = derive_keys(&shared);
        let mac = hmac_sha256(&keys.mu, &header.routing);
        if !ct_eq(&mac, &header.mac) {
            shared.wipe();
            return Err(SphinxError::MacMismatch);
        }
        let mut extended = [0u8; EXTENDED_LEN];
        extended[..ROUTING_LEN].copy_from_slice(&header.routing);
        chacha20_xor(&keys.rho, &ZERO_NONCE, &mut extended);
        let lioness_keys = LionessKeys::from_pi(&keys.pi);
        lioness::decrypt(&lioness_keys, body).map_err(|_| SphinxError::PacketLength)?;
        let peeled = if extended[0] == HOP_RELAY {
            relay(&extended, &header, &keys.blind, head)?
        } else {
            Peeled::Final {
                v2: extended[0] == HOP_FINAL && extended[FINAL_FLAG_AT] == REPLY_V2_FLAG,
                delivery_id: delivery_id(&shared),
            }
        };
        shared.wipe();
        Ok(peeled)
    }

    fn relay(
        extended: &[u8; EXTENDED_LEN],
        header: &Header,
        blind: &curve25519::Scalar,
        head: &mut [u8; HEADER_LEN],
    ) -> Result<Peeled, SphinxError> {
        let end = ADDRESS_AT + usize::from(extended[1]);
        if end > SHIFT {
            return Err(SphinxError::BadAddress);
        }
        let next = extended
            .get(ADDRESS_AT..end)
            .ok_or(SphinxError::BadAddress)?
            .to_vec();
        if core::str::from_utf8(&next).is_err() {
            return Err(SphinxError::BadAddress);
        }
        let mut mac = [0u8; MAC_LEN];
        mac.copy_from_slice(&extended[2..ADDRESS_AT]);
        let mut routing = [0u8; ROUTING_LEN];
        routing.copy_from_slice(&extended[SHIFT..]);
        let next_header = Header {
            ephemeral: x25519::x25519_unclamped(blind, &header.ephemeral),
            routing,
            mac,
            nonce: 0,
        };
        next_header.write(head);
        Ok(Peeled::Relay {
            next,
            v2: end <= RELAY_FLAG_AT && extended[RELAY_FLAG_AT] == REPLY_V2_FLAG,
        })
    }
}
