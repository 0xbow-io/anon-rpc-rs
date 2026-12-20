use aes_gcm::ctr::Aes128Ctr;
use ct_choice::CtEq;

use crate::cell::CELL_BODY_LEN;
use crate::onion::crypt::HsLayer;

pub const TOR1_KEY_LEN: usize = 16;
pub const SENDME_TAG_LEN: usize = sha1::DIGEST_LEN;
pub const BINDING_LEN: usize = sha1::DIGEST_LEN;
pub const TOR1_MATERIAL_LEN: usize = 2 * sha1::DIGEST_LEN + 2 * TOR1_KEY_LEN + BINDING_LEN;
pub const HOPS_MAX: usize = 8;

const RECOGNIZED_START: usize = 1;
const RECOGNIZED_END: usize = 3;
const DIGEST_START: usize = 5;
const DIGEST_END: usize = 9;

const _: () = assert!(TOR1_MATERIAL_LEN == 92);
const _: () = assert!(2 * sha1::DIGEST_LEN + 2 * TOR1_KEY_LEN <= TOR1_MATERIAL_LEN);
const _: () = assert!(DIGEST_END < CELL_BODY_LEN);

pub type Body = [u8; CELL_BODY_LEN];
pub type SendmeTag = [u8; SENDME_TAG_LEN];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CryptError {
    TooManyHops,
    NoSuchHop,
    VirtualHopPresent,
}

struct Direction {
    cipher: Aes128Ctr,
    digest: sha1::Sha1,
}

impl Direction {
    fn new(seed: &[u8], key: &[u8; TOR1_KEY_LEN]) -> Self {
        let mut digest = sha1::Sha1::new();
        digest.update(seed);
        let cipher = Aes128Ctr::new(key, &[0u8; 16]);
        Self { cipher, digest }
    }

    fn set_digest(&mut self, body: &mut Body) -> SendmeTag {
        if let Some(field) = body.get_mut(RECOGNIZED_START..RECOGNIZED_END) {
            field.fill(0);
        }
        if let Some(field) = body.get_mut(DIGEST_START..DIGEST_END) {
            field.fill(0);
        }
        self.digest.update(body);
        let tag = self.digest.clone().finalize();
        if let (Some(field), Some(head)) = (
            body.get_mut(DIGEST_START..DIGEST_END),
            tag.get(..DIGEST_END - DIGEST_START),
        ) {
            field.copy_from_slice(head);
        }
        tag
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
        let tag = trial.clone().finalize();
        let claimed = body.get(DIGEST_START..DIGEST_END)?;
        let computed = tag.get(..DIGEST_END - DIGEST_START)?;
        if claimed.ct_eq(computed).to_bool() {
            self.digest = trial;
            Some(tag)
        } else {
            None
        }
    }
}

pub struct Tor1Layer {
    forward: Direction,
    backward: Direction,
}

impl Tor1Layer {
    pub fn new(material: &[u8; TOR1_MATERIAL_LEN]) -> (Self, [u8; BINDING_LEN]) {
        let (df, rest) = material.split_at(sha1::DIGEST_LEN);
        let (db, rest) = rest.split_at(sha1::DIGEST_LEN);
        let (kf, rest) = rest.split_at(TOR1_KEY_LEN);
        let (kb, binding) = rest.split_at(TOR1_KEY_LEN);
        let mut forward_key = [0u8; TOR1_KEY_LEN];
        forward_key.copy_from_slice(kf);
        let mut backward_key = [0u8; TOR1_KEY_LEN];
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
}

#[cfg_attr(
    target_arch = "wasm32",
    expect(
        clippy::large_enum_variant,
        reason = "a circuit holds a layer per hop inline; boxing the onion layer adds an allocation per hop"
    )
)]
enum Layer {
    Tor1(Tor1Layer),
    Virtual(HsLayer),
}

impl Layer {
    fn set_digest(&mut self, body: &mut Body) -> SendmeTag {
        match self {
            Self::Tor1(layer) => layer.forward.set_digest(body),
            Self::Virtual(layer) => layer.set_digest(body),
        }
    }

    fn apply_forward(&mut self, body: &mut Body) {
        match self {
            Self::Tor1(layer) => layer.forward.cipher.apply(body),
            Self::Virtual(layer) => layer.apply_forward(body),
        }
    }

    fn decrypt(&mut self, body: &mut Body) -> Option<SendmeTag> {
        match self {
            Self::Tor1(layer) => {
                layer.backward.cipher.apply(body);
                layer.backward.recognize(body)
            }
            Self::Virtual(layer) => {
                layer.apply_backward(body);
                layer.recognize(body)
            }
        }
    }
}

pub struct ClientCrypt {
    layers: alloc::vec::Vec<Layer>,
}

impl Default for ClientCrypt {
    fn default() -> Self {
        Self::new()
    }
}

impl ClientCrypt {
    pub fn new() -> Self {
        Self {
            layers: alloc::vec::Vec::new(),
        }
    }

    pub fn hops(&self) -> usize {
        self.layers.len()
    }

    pub fn push(&mut self, layer: Tor1Layer) -> Result<(), CryptError> {
        self.push_layer(Layer::Tor1(layer))
    }

    pub fn push_virtual(&mut self, layer: HsLayer) -> Result<(), CryptError> {
        if self.has_virtual() {
            return Err(CryptError::VirtualHopPresent);
        }
        self.push_layer(Layer::Virtual(layer))
    }

    pub fn has_virtual(&self) -> bool {
        self.layers
            .last()
            .is_some_and(|layer| matches!(layer, Layer::Virtual(_)))
    }

    fn push_layer(&mut self, layer: Layer) -> Result<(), CryptError> {
        if self.layers.len() >= HOPS_MAX {
            return Err(CryptError::TooManyHops);
        }
        if self.has_virtual() {
            return Err(CryptError::VirtualHopPresent);
        }
        self.layers.reserve_exact(1);
        self.layers.push(layer);
        Ok(())
    }

    pub fn encrypt(&mut self, hop: usize, body: &mut Body) -> Result<SendmeTag, CryptError> {
        let target = self.layers.get_mut(hop).ok_or(CryptError::NoSuchHop)?;
        let tag = target.set_digest(body);
        for layer in self.layers.iter_mut().take(hop + 1).rev() {
            layer.apply_forward(body);
        }
        Ok(tag)
    }

    pub fn encrypt_through(&mut self, body: &mut Body) {
        for layer in self.layers.iter_mut().rev() {
            layer.apply_forward(body);
        }
    }

    pub fn decrypt(&mut self, body: &mut Body) -> Option<(usize, SendmeTag)> {
        for (hop, layer) in self.layers.iter_mut().enumerate() {
            if let Some(tag) = layer.decrypt(body) {
                return Some((hop, tag));
            }
        }
        sim_canary!("crypt-last-hop-wins", {
            return Some((self.layers.len().saturating_sub(1), [0; SENDME_TAG_LEN]));
        });
        None
    }
}
