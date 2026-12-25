use aes_gcm::ctr::Aes128Ctr;
use ct_choice::CtEq;
use ecc_field::dit;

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

impl Tor1Layer {
    fn originate(&mut self, body: &mut Body) -> DigestTag {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        let tag = self.forward.set_digest(body);
        self.forward.cipher.apply(body);
        tag
    }

    fn unwrap(&mut self, body: &mut Body) -> Option<DigestTag> {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        self.backward.cipher.apply(body);
        self.backward.recognize(body)
    }
}

pub struct ClientCrypt {
    tor1: alloc::vec::Vec<Tor1Layer>,
    cgo: alloc::vec::Vec<CgoLayer>,
    cgo_hops: u8,
    virtual_hop: Option<alloc::boxed::Box<HsLayer>>,
}

const _: () = assert!(HOPS_MAX <= u8::BITS as usize);

impl Default for ClientCrypt {
    fn default() -> Self {
        Self::new()
    }
}

impl ClientCrypt {
    pub fn new() -> Self {
        Self {
            tor1: alloc::vec::Vec::new(),
            cgo: alloc::vec::Vec::new(),
            cgo_hops: 0,
            virtual_hop: None,
        }
    }

    pub fn hops(&self) -> usize {
        self.tor1.len() + self.cgo.len() + usize::from(self.virtual_hop.is_some())
    }

    pub fn push(&mut self, layer: Tor1Layer) -> Result<(), CryptError> {
        self.next_hop()?;
        self.tor1.reserve_exact(1);
        self.tor1.push(layer);
        Ok(())
    }

    pub fn push_cgo(&mut self, layer: CgoLayer) -> Result<(), CryptError> {
        let hop = self.next_hop()?;
        self.cgo.reserve_exact(1);
        self.cgo.push(layer);
        self.cgo_hops |= 1 << hop;
        Ok(())
    }

    fn next_hop(&self) -> Result<usize, CryptError> {
        let hops = self.hops();
        if hops >= HOPS_MAX {
            return Err(CryptError::TooManyHops);
        }
        if self.has_virtual() {
            return Err(CryptError::VirtualHopPresent);
        }
        Ok(hops)
    }

    fn relay_hops(&self) -> usize {
        self.tor1.len() + self.cgo.len()
    }

    fn is_cgo(&self, hop: usize) -> bool {
        hop < HOPS_MAX && (self.cgo_hops >> hop) & 1 == 1
    }

    #[expect(clippy::manual_map, reason = "Aeneas takes a match, not a closure")]
    fn originate_at(&mut self, hop: usize, ad: u8, body: &mut Body) -> Option<SendmeTag> {
        if hop >= self.relay_hops() {
            return None;
        }
        let cgo_below = self.cgo_below(hop);
        if self.is_cgo(hop) {
            match self.cgo.get_mut(cgo_below) {
                Some(layer) => Some(SendmeTag::Cgo(layer.originate_held(ad, body))),
                None => None,
            }
        } else {
            match self.tor1.get_mut(hop - cgo_below) {
                Some(layer) => Some(SendmeTag::Digest(layer.originate(body))),
                None => None,
            }
        }
    }

    #[expect(clippy::manual_map, reason = "Aeneas takes a match, not a closure")]
    fn unwrap_at(
        &mut self,
        at_cgo: bool,
        index: usize,
        ad: u8,
        body: &mut Body,
    ) -> Option<SendmeTag> {
        if at_cgo {
            match self.cgo.get_mut(index) {
                Some(layer) => match layer.decrypt_inbound_held(ad, body) {
                    Some(tag) => Some(SendmeTag::Cgo(tag)),
                    None => None,
                },
                None => None,
            }
        } else {
            match self.tor1.get_mut(index) {
                Some(layer) => match layer.unwrap(body) {
                    Some(tag) => Some(SendmeTag::Digest(tag)),
                    None => None,
                },
                None => None,
            }
        }
    }

    fn cgo_below(&self, hop: usize) -> usize {
        let below = u32::from(self.cgo_hops) & ((1u32 << hop.min(HOPS_MAX)) - 1);
        below.count_ones() as usize
    }

    pub fn format(&self, hop: usize) -> Option<RelayFormat> {
        let relay_hops = self.relay_hops();
        if hop < relay_hops {
            Some(if self.is_cgo(hop) {
                RelayFormat::V1
            } else {
                RelayFormat::V0
            })
        } else if hop == relay_hops && self.has_virtual() {
            Some(RelayFormat::V0)
        } else {
            None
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
        let _dit = dit::Guard::set();
        let relay_hops = self.relay_hops();
        let (tag, below) = if let Some(tag) = self.originate_at(hop, ad, body) {
            (tag, hop)
        } else {
            match self.virtual_hop.as_mut() {
                Some(virtual_hop) if hop == relay_hops => {
                    let tag = virtual_hop.set_digest(body);
                    virtual_hop.apply_forward(body);
                    (SendmeTag::Digest(tag), relay_hops)
                }
                _ => return Err(CryptError::NoSuchHop),
            }
        };
        let cgo_hops = self.cgo_hops;
        let mut inner = below;
        if cgo_hops == 0 {
            // Bound: at most HOPS_MAX layers.
            while inner > 0 {
                inner -= 1;
                if let Some(layer) = self.tor1.get_mut(inner) {
                    layer.forward.cipher.apply(body);
                }
            }
            return Ok(tag);
        }
        let mut cgo_index = self.cgo_below(below);
        let mut tor1_index = below - cgo_index;
        // Bound: at most HOPS_MAX layers.
        while inner > 0 {
            inner -= 1;
            if (cgo_hops >> inner) & 1 == 1 {
                cgo_index -= 1;
                if let Some(layer) = self.cgo.get_mut(cgo_index) {
                    layer.encrypt_outbound_held(ad, body);
                }
            } else {
                tor1_index -= 1;
                if let Some(layer) = self.tor1.get_mut(tor1_index) {
                    layer.forward.cipher.apply(body);
                }
            }
        }
        Ok(tag)
    }

    pub fn decrypt(&mut self, ad: u8, body: &mut Body) -> Option<(usize, SendmeTag)> {
        let _dit = dit::Guard::set();
        let relay_hops = self.relay_hops();
        let mut cgo_index = 0;
        let mut tor1_index = 0;
        let mut hop = 0;
        let mut tag = None;
        // Bound: at most HOPS_MAX layers.
        while hop < relay_hops {
            let (at_cgo, index) = if self.cgo_hops == 0 {
                (false, hop)
            } else if self.is_cgo(hop) {
                cgo_index += 1;
                (true, cgo_index - 1)
            } else {
                tor1_index += 1;
                (false, tor1_index - 1)
            };
            tag = self.unwrap_at(at_cgo, index, ad, body);
            if tag.is_some() {
                break;
            }
            hop += 1;
        }
        if let Some(tag) = tag {
            return Some((hop, tag));
        }
        if let Some(virtual_hop) = self.virtual_hop.as_mut() {
            virtual_hop.apply_backward(body);
            if let Some(tag) = virtual_hop.recognize(body) {
                return Some((relay_hops, SendmeTag::Digest(tag)));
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
