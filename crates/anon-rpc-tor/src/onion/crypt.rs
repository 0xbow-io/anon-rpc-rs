use aes_gcm::ctr::Aes256Ctr;
use ct_choice::CtEq;
use keccak_kmac::Sha3_256;

use crate::cell::CELL_BODY_LEN;
use crate::crypt::{BINDING_LEN, Body, SENDME_TAG_LEN, SendmeTag};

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
const _: () = assert!(DIGEST_END < CELL_BODY_LEN);

struct Direction {
    cipher: Aes256Ctr,
    digest: Sha3_256,
}

impl Direction {
    fn new(seed: &[u8], key: &[u8]) -> Self {
        let mut digest = Sha3_256::new();
        digest.update(seed);
        let mut key_array = [0u8; KEY_LEN];
        if let Some(key) = key.get(..KEY_LEN) {
            key_array.copy_from_slice(key);
        }
        let cipher = Aes256Ctr::new(&key_array, &IV);
        key_array.fill(0);
        Self { cipher, digest }
    }

    fn tag(digest: &Sha3_256) -> [u8; DIGEST_LEN] {
        digest.clone().finalize()
    }

    fn set_digest(&mut self, body: &mut Body) -> SendmeTag {
        if let Some(field) = body.get_mut(RECOGNIZED_START..RECOGNIZED_END) {
            field.fill(0);
        }
        if let Some(field) = body.get_mut(DIGEST_START..DIGEST_END) {
            field.fill(0);
        }
        self.digest.update(body);
        let digest = Self::tag(&self.digest);
        if let (Some(field), Some(head)) = (
            body.get_mut(DIGEST_START..DIGEST_END),
            digest.get(..DIGEST_END - DIGEST_START),
        ) {
            field.copy_from_slice(head);
        }
        sendme_tag(&digest)
    }

    fn recognize(&mut self, body: &Body) -> Option<SendmeTag> {
        let recognized = body.get(RECOGNIZED_START..RECOGNIZED_END)?;
        if recognized != [0, 0] {
            return None;
        }
        let mut trial = self.digest.clone();
        trial.update(body.get(..DIGEST_START)?);
        trial.update(&[0; DIGEST_END - DIGEST_START]);
        trial.update(body.get(DIGEST_END..)?);
        let digest = Self::tag(&trial);
        let claimed = body.get(DIGEST_START..DIGEST_END)?;
        let computed = digest.get(..DIGEST_END - DIGEST_START)?;
        if claimed.ct_eq(computed).to_bool() {
            self.digest = trial;
            Some(sendme_tag(&digest))
        } else {
            None
        }
    }
}

fn sendme_tag(digest: &[u8; DIGEST_LEN]) -> SendmeTag {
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
        let (df, rest) = material.split_at(DIGEST_LEN);
        let (db, rest) = rest.split_at(DIGEST_LEN);
        let (kf, rest) = rest.split_at(KEY_LEN);
        let (kb, binding) = rest.split_at(KEY_LEN);
        let mut binding_out = [0u8; BINDING_LEN];
        binding_out.copy_from_slice(binding);
        let layer = Self {
            forward: Direction::new(df, kf),
            backward: Direction::new(db, kb),
        };
        (layer, binding_out)
    }

    pub fn originate(&mut self, body: &mut Body) -> SendmeTag {
        let tag = self.forward.set_digest(body);
        self.forward.cipher.apply(body);
        tag
    }

    pub fn decrypt(&mut self, body: &mut Body) -> Option<SendmeTag> {
        self.backward.cipher.apply(body);
        self.backward.recognize(body)
    }
}
