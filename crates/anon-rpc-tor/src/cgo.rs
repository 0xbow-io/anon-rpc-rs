use aes_gcm::block::{Aes128Dec, Aes128Enc};
use aes_gcm::ctr::Aes128Ctr;
use aes_gcm::polyval::{Polyval, PolyvalBlock};
use ct_choice::CtEq;
use ct_wipe::Wipe;
use ecc_field::dit;

use crate::cell::CELL_BODY_LEN;
use crate::crypt::{BINDING_LEN, Body};

pub const CGO_BLOCK_LEN: usize = 16;
pub const CGO_TAG_LEN: usize = 16;
pub const CGO_PAYLOAD_LEN: usize = CELL_BODY_LEN - CGO_TAG_LEN;
pub const CGO_HALF_KEY_LEN: usize = 32;
pub const CGO_KEY_LEN: usize = 2 * CGO_HALF_KEY_LEN;
pub const CGO_STATE_LEN: usize = CGO_KEY_LEN + CGO_BLOCK_LEN;
pub const CGO_MATERIAL_LEN: usize = 2 * CGO_STATE_LEN + BINDING_LEN;

const AES_KEY_LEN: usize = 16;
const TWEAK_BLOCKS: usize = 32;
const PRF_IV_MASK: u8 = 0xc0;
const PRF_UPDATE_BLOCKS: u128 = 31;
const ZERO_IV: Block = [0; CGO_BLOCK_LEN];

const _: () = assert!(CGO_PAYLOAD_LEN == 493);
const _: () = assert!(CGO_MATERIAL_LEN == 180);
const _: () = assert!(CGO_TAG_LEN + 1 + CGO_PAYLOAD_LEN <= TWEAK_BLOCKS * CGO_BLOCK_LEN);
const _: () = assert!(CGO_TAG_LEN + 1 + CGO_PAYLOAD_LEN > (TWEAK_BLOCKS - 1) * CGO_BLOCK_LEN);
const _: () = assert!(CGO_PAYLOAD_LEN.div_ceil(CGO_BLOCK_LEN) as u128 <= PRF_UPDATE_BLOCKS);
const _: () = assert!(PRF_UPDATE_BLOCKS < (PRF_IV_MASK ^ 0xff) as u128 + 1);

pub type Block = [u8; CGO_BLOCK_LEN];
pub type CgoTag = [u8; CGO_TAG_LEN];
pub type Payload = [u8; CGO_PAYLOAD_LEN];

pub trait EtDirection {
    fn keyed(key: &[u8; AES_KEY_LEN]) -> Self;
    fn apply(&self, block: &mut Block);
}

pub struct Encrypt(Aes128Enc);
pub struct Decrypt(Aes128Dec);

impl EtDirection for Encrypt {
    fn keyed(key: &[u8; AES_KEY_LEN]) -> Self {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        Self(Aes128Enc::new(key))
    }

    fn apply(&self, block: &mut Block) {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        self.0.encrypt(block);
    }
}

impl EtDirection for Decrypt {
    fn keyed(key: &[u8; AES_KEY_LEN]) -> Self {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        Self(Aes128Dec::new(key))
    }

    fn apply(&self, block: &mut Block) {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        self.0.decrypt(block);
    }
}

fn pair<const A: usize, const B: usize>(octets: &[u8]) -> Option<(&[u8; A], &[u8; B])> {
    let (head, tail) = octets.split_first_chunk::<A>()?;
    Some((head, tail.try_into().ok()?))
}

fn halves(keys: &[u8; CGO_HALF_KEY_LEN]) -> (&[u8; AES_KEY_LEN], &[u8; AES_KEY_LEN]) {
    pair(keys).unwrap_or((&[0; AES_KEY_LEN], &[0; AES_KEY_LEN]))
}

fn xor_block(into: &mut Block, from: &Block) {
    // Bound: sixteen octets.
    for (a, b) in into.iter_mut().zip(from) {
        *a ^= b;
    }
}

pub struct Et<D> {
    kb: D,
    ku: Polyval,
}

impl<D: EtDirection> Et<D> {
    pub fn new(keys: &[u8; CGO_HALF_KEY_LEN]) -> Self {
        let _dit = dit::Guard::set();
        let (kb, ku) = halves(keys);
        Self {
            kb: D::keyed(kb),
            ku: Polyval::new(ku),
        }
    }

    fn tweak_hash(&self, tag: &Block, ad: u8, payload: &Payload) -> Block {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        let mut blocks = [[0u8; CGO_BLOCK_LEN]; TWEAK_BLOCKS];
        let flat = blocks.as_flattened_mut();
        if let Some((head, rest)) = flat.split_first_chunk_mut::<CGO_TAG_LEN>() {
            *head = *tag;
            if let Some((slot, tail)) = rest.split_first_mut() {
                *slot = ad;
                if let Some(text) = tail.get_mut(..CGO_PAYLOAD_LEN) {
                    text.copy_from_slice(payload);
                }
            }
        }
        let hash = self.ku.hash(&blocks);
        blocks.wipe();
        hash
    }

    pub fn apply(&self, tag: &Block, ad: u8, payload: &Payload, block: &mut Block) {
        let _dit = dit::Guard::set();
        let mut mask = self.tweak_hash(tag, ad, payload);
        xor_block(block, &mask);
        self.kb.apply(block);
        xor_block(block, &mask);
        mask.wipe();
    }
}

pub struct Prf {
    k: Aes128Ctr,
    b: PolyvalBlock,
}

impl Prf {
    pub fn new(keys: &[u8; CGO_HALF_KEY_LEN]) -> Self {
        let _dit = dit::Guard::set();
        let (k, b) = halves(keys);
        Self {
            k: Aes128Ctr::new(k, &ZERO_IV),
            b: PolyvalBlock::new(b),
        }
    }

    fn restart(&mut self, tweak: &Block, offset: u128) {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        let mut iv = self.b.hash_one(tweak);
        if let Some(last) = iv.last_mut() {
            *last &= PRF_IV_MASK;
        }
        let mut start = u128::from_be_bytes(iv).wrapping_add(offset).to_be_bytes();
        self.k.restart(&start);
        iv.wipe();
        start.wipe();
    }

    pub fn xor_payload(&mut self, tweak: &Block, payload: &mut Payload) {
        let _dit = dit::Guard::set();
        self.restart(tweak, 0);
        self.k.apply(payload);
    }

    pub fn update_stream(&mut self, tweak: &Block) -> [u8; CGO_STATE_LEN] {
        let _dit = dit::Guard::set();
        let mut stream = [0u8; CGO_STATE_LEN];
        self.restart(tweak, PRF_UPDATE_BLOCKS);
        self.k.apply(&mut stream);
        stream
    }
}

pub struct Uiv<D> {
    j: Et<D>,
    s: Prf,
}

fn split_body(body: &mut Body) -> Option<(&mut Block, &mut Payload)> {
    let (left, right) = body.split_first_chunk_mut::<CGO_TAG_LEN>()?;
    Some((left, right.try_into().ok()?))
}

fn split_keys(keys: &[u8; CGO_KEY_LEN]) -> (&[u8; CGO_HALF_KEY_LEN], &[u8; CGO_HALF_KEY_LEN]) {
    pair(keys).unwrap_or((&[0; CGO_HALF_KEY_LEN], &[0; CGO_HALF_KEY_LEN]))
}

impl<D: EtDirection> Uiv<D> {
    pub fn new(keys: &[u8; CGO_KEY_LEN]) -> Self {
        let _dit = dit::Guard::set();
        let (j, s) = split_keys(keys);
        Self {
            j: Et::new(j),
            s: Prf::new(s),
        }
    }

    pub fn update(&mut self, nonce: &mut Block) {
        let _dit = dit::Guard::set();
        let mut seed = self.s.update_stream(nonce);
        let (keys, next) = split_seed(&seed);
        *self = Self::new(keys);
        *nonce = *next;
        seed.wipe();
    }
}

fn split_seed(seed: &[u8; CGO_STATE_LEN]) -> (&[u8; CGO_KEY_LEN], &Block) {
    pair(seed).unwrap_or((&[0; CGO_KEY_LEN], &ZERO_IV))
}

impl Uiv<Encrypt> {
    pub fn encrypt(&mut self, tag: &Block, ad: u8, body: &mut Body) {
        let _dit = dit::Guard::set();
        let split = split_body(body);
        assert!(split.is_some(), "a body is a tag and a payload");
        if let Some((left, right)) = split {
            self.j.apply(tag, ad, right, left);
            self.s.xor_payload(left, right);
        }
    }
}

impl Uiv<Decrypt> {
    pub fn decrypt(&mut self, tag: &Block, ad: u8, body: &mut Body) {
        let _dit = dit::Guard::set();
        let split = split_body(body);
        assert!(split.is_some(), "a body is a tag and a payload");
        if let Some((left, right)) = split {
            self.s.xor_payload(left, right);
            self.j.apply(tag, ad, right, left);
        }
    }
}

pub struct CgoState<D> {
    uiv: Uiv<D>,
    nonce: Block,
    tag: Block,
}

impl<D: EtDirection> CgoState<D> {
    pub fn new(seed: &[u8; CGO_STATE_LEN]) -> Self {
        Self::resume(seed, &[0; CGO_TAG_LEN])
    }

    pub fn resume(seed: &[u8; CGO_STATE_LEN], tag: &Block) -> Self {
        let _dit = dit::Guard::set();
        let (keys, nonce) = split_seed(seed);
        Self {
            uiv: Uiv::new(keys),
            nonce: *nonce,
            tag: *tag,
        }
    }
}

impl<D> Drop for CgoState<D> {
    fn drop(&mut self) {
        self.nonce.wipe();
        self.tag.wipe();
    }
}

fn first_block(body: &Body) -> Block {
    body.first_chunk::<CGO_BLOCK_LEN>()
        .copied()
        .unwrap_or(ZERO_IV)
}

fn set_first_block(body: &mut Body, block: &Block) {
    if let Some(head) = body.first_chunk_mut::<CGO_BLOCK_LEN>() {
        *head = *block;
    }
}

fn split_material(
    material: &[u8; CGO_MATERIAL_LEN],
) -> (
    &[u8; CGO_STATE_LEN],
    &[u8; CGO_STATE_LEN],
    [u8; BINDING_LEN],
) {
    const ZERO: [u8; CGO_STATE_LEN] = [0; CGO_STATE_LEN];
    let (forward, rest) = pair::<CGO_STATE_LEN, { CGO_STATE_LEN + BINDING_LEN }>(material)
        .unwrap_or((&ZERO, &[0; CGO_STATE_LEN + BINDING_LEN]));
    let (backward, binding) =
        pair::<CGO_STATE_LEN, BINDING_LEN>(rest).unwrap_or((&ZERO, &[0; BINDING_LEN]));
    (forward, backward, *binding)
}

pub struct CgoLayer {
    forward: CgoState<Decrypt>,
    backward: CgoState<Decrypt>,
}

impl CgoLayer {
    pub fn new(material: &[u8; CGO_MATERIAL_LEN]) -> (Self, [u8; BINDING_LEN]) {
        let _dit = dit::Guard::set();
        let (forward, backward, binding) = split_material(material);
        let layer = Self {
            forward: CgoState::new(forward),
            backward: CgoState::new(backward),
        };
        (layer, binding)
    }

    pub fn from_states(forward: CgoState<Decrypt>, backward: CgoState<Decrypt>) -> Self {
        Self { forward, backward }
    }

    pub fn originate(&mut self, ad: u8, body: &mut Body) -> CgoTag {
        let _dit = dit::Guard::set();
        set_first_block(body, &self.forward.nonce);
        self.encrypt_outbound(ad, body);
        let state = &mut self.forward;
        state.uiv.update(&mut state.nonce);
        first_block(body)
    }

    pub fn encrypt_outbound(&mut self, ad: u8, body: &mut Body) {
        let _dit = dit::Guard::set();
        let state = &mut self.forward;
        let next = first_block(body);
        state.uiv.decrypt(&state.tag, ad, body);
        state.tag = next;
    }

    pub fn decrypt_inbound(&mut self, ad: u8, body: &mut Body) -> Option<CgoTag> {
        let _dit = dit::Guard::set();
        let state = &mut self.backward;
        let mut arrived = first_block(body);
        state.uiv.decrypt(&state.tag, ad, body);
        state.tag = arrived;
        let recognized = first_block(body).ct_eq(&state.nonce).to_bool();
        if sim_canary!("cgo-tampered-cell-accepted") || recognized {
            if !sim_canary!("cgo-state-skips-update") {
                state.uiv.update(&mut arrived);
                state.nonce = arrived;
            }
            return Some(state.tag);
        }
        None
    }
}

pub struct CgoRelayLayer {
    forward: CgoState<Encrypt>,
    backward: CgoState<Encrypt>,
}

impl CgoRelayLayer {
    pub fn new(material: &[u8; CGO_MATERIAL_LEN]) -> (Self, [u8; BINDING_LEN]) {
        let _dit = dit::Guard::set();
        let (forward, backward, binding) = split_material(material);
        let layer = Self {
            forward: CgoState::new(forward),
            backward: CgoState::new(backward),
        };
        (layer, binding)
    }

    pub fn from_states(forward: CgoState<Encrypt>, backward: CgoState<Encrypt>) -> Self {
        Self { forward, backward }
    }

    pub fn decrypt_outbound(&mut self, ad: u8, body: &mut Body) -> Option<CgoTag> {
        let _dit = dit::Guard::set();
        let state = &mut self.forward;
        let arrived = first_block(body);
        state.uiv.encrypt(&state.tag, ad, body);
        state.tag = first_block(body);
        if state.tag.ct_eq(&state.nonce).to_bool() {
            state.uiv.update(&mut state.nonce);
            return Some(arrived);
        }
        None
    }

    pub fn originate(&mut self, ad: u8, body: &mut Body) -> CgoTag {
        let _dit = dit::Guard::set();
        set_first_block(body, &self.backward.nonce);
        self.encrypt_inbound(ad, body);
        let state = &mut self.backward;
        state.nonce = first_block(body);
        state.uiv.update(&mut state.nonce);
        state.tag
    }

    pub fn encrypt_inbound(&mut self, ad: u8, body: &mut Body) {
        let _dit = dit::Guard::set();
        let state = &mut self.backward;
        state.uiv.encrypt(&state.tag, ad, body);
        state.tag = first_block(body);
    }
}
