use aes_gcm::ctr::Aes128Ctr;
use ct_choice::CtEq;

use crate::cell::CELL_BODY_LEN;
use crate::cgo::{CGO_TAG_LEN, CgoLayer};
use crate::onion::crypt::HsLayer;
use crate::relay::RelayFormat;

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
pub type DigestTag = [u8; SENDME_TAG_LEN];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SendmeTag {
    Digest(DigestTag),
    Cgo([u8; CGO_TAG_LEN]),
}

impl SendmeTag {
    pub fn as_slice(&self) -> &[u8] {
        match self {
            Self::Digest(tag) => tag,
            Self::Cgo(tag) => tag,
        }
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }
}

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

    fn set_digest(&mut self, body: &mut Body) -> DigestTag {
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

    fn recognize(&mut self, body: &Body) -> Option<DigestTag> {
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

#[expect(
    clippy::large_enum_variant,
    reason = "a tor1 layer stays inline as before; the larger CGO layer is boxed"
)]
pub enum Layer {
    Tor1(Tor1Layer),
    Cgo(alloc::boxed::Box<CgoLayer>),
}

impl Layer {
    fn format(&self) -> RelayFormat {
        match self {
            Self::Tor1(_) => RelayFormat::V0,
            Self::Cgo(_) => RelayFormat::V1,
        }
    }

    fn originate(&mut self, ad: u8, body: &mut Body) -> SendmeTag {
        match self {
            Self::Tor1(layer) => {
                let tag = layer.forward.set_digest(body);
                layer.forward.cipher.apply(body);
                SendmeTag::Digest(tag)
            }
            Self::Cgo(layer) => SendmeTag::Cgo(layer.originate(ad, body)),
        }
    }

    fn wrap(&mut self, ad: u8, body: &mut Body) {
        match self {
            Self::Tor1(layer) => layer.forward.cipher.apply(body),
            Self::Cgo(layer) => layer.encrypt_outbound(ad, body),
        }
    }

    fn unwrap(&mut self, ad: u8, body: &mut Body) -> Option<SendmeTag> {
        match self {
            Self::Tor1(layer) => {
                layer.backward.cipher.apply(body);
                layer.backward.recognize(body).map(SendmeTag::Digest)
            }
            Self::Cgo(layer) => layer.decrypt_inbound(ad, body).map(SendmeTag::Cgo),
        }
    }
}

pub struct ClientCrypt {
    layers: alloc::vec::Vec<Layer>,
    virtual_hop: Option<alloc::boxed::Box<HsLayer>>,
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
            virtual_hop: None,
        }
    }

    pub fn hops(&self) -> usize {
        self.layers.len() + usize::from(self.virtual_hop.is_some())
    }

    pub fn push(&mut self, layer: Tor1Layer) -> Result<(), CryptError> {
        self.push_layer(Layer::Tor1(layer))
    }

    pub fn push_cgo(&mut self, layer: CgoLayer) -> Result<(), CryptError> {
        self.push_layer(Layer::Cgo(alloc::boxed::Box::new(layer)))
    }

    fn push_layer(&mut self, layer: Layer) -> Result<(), CryptError> {
        if self.hops() >= HOPS_MAX {
            return Err(CryptError::TooManyHops);
        }
        if self.has_virtual() {
            return Err(CryptError::VirtualHopPresent);
        }
        self.layers.reserve_exact(1);
        self.layers.push(layer);
        Ok(())
    }

    pub fn format(&self, hop: usize) -> Option<RelayFormat> {
        match self.layers.get(hop) {
            Some(layer) => Some(layer.format()),
            None if hop == self.layers.len() && self.has_virtual() => Some(RelayFormat::V0),
            None => None,
        }
    }

    pub fn push_virtual(&mut self, layer: HsLayer) -> Result<(), CryptError> {
        if self.has_virtual() {
            return Err(CryptError::VirtualHopPresent);
        }
        if self.hops() >= HOPS_MAX {
            return Err(CryptError::TooManyHops);
        }
        self.virtual_hop = Some(alloc::boxed::Box::new(layer));
        Ok(())
    }

    pub fn has_virtual(&self) -> bool {
        self.virtual_hop.is_some()
    }

    pub fn encrypt(
        &mut self,
        hop: usize,
        ad: u8,
        body: &mut Body,
    ) -> Result<SendmeTag, CryptError> {
        let relay_hops = self.layers.len();
        let (tag, below) = match (self.layers.get_mut(hop), self.virtual_hop.as_mut()) {
            (Some(target), _) => (target.originate(ad, body), hop),
            (None, Some(virtual_hop)) if hop == relay_hops => {
                let tag = virtual_hop.set_digest(body);
                virtual_hop.apply_forward(body);
                (SendmeTag::Digest(tag), relay_hops)
            }
            _ => return Err(CryptError::NoSuchHop),
        };
        // Bound: at most HOPS_MAX layers.
        for layer in self.layers.iter_mut().take(below).rev() {
            layer.wrap(ad, body);
        }
        Ok(tag)
    }

    pub fn decrypt(&mut self, ad: u8, body: &mut Body) -> Option<(usize, SendmeTag)> {
        // Bound: at most HOPS_MAX layers.
        for (hop, layer) in self.layers.iter_mut().enumerate() {
            if let Some(tag) = layer.unwrap(ad, body) {
                return Some((hop, tag));
            }
        }
        if let Some(virtual_hop) = self.virtual_hop.as_mut() {
            virtual_hop.apply_backward(body);
            if let Some(tag) = virtual_hop.recognize(body) {
                return Some((self.layers.len(), SendmeTag::Digest(tag)));
            }
        }
        sim_canary!("crypt-last-hop-wins", {
            return Some((
                self.hops().saturating_sub(1),
                SendmeTag::Digest([0; SENDME_TAG_LEN]),
            ));
        });
        None
    }
}
