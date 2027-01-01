use alloc::string::String;
use alloc::vec::Vec;

use crate::address::Recipient;
use crate::crypt::KEY_LEN;
use crate::packet::Rotation;
use crate::rng::Drbg;
use crate::sphinx::{Hop, Route};

pub const LAYERS: usize = 3;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gateway {
    pub identity: [u8; KEY_LEN],
    pub hop: Hop,
    pub entry: Option<Entry>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub host: String,
    pub wss_port: Option<u16>,
    pub ws_port: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitNode {
    pub recipient: Recipient,
    pub reports_mtu: bool,
    pub weight: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Topology {
    pub rotation: u32,
    pub layers: [Vec<Hop>; LAYERS],
    pub gateways: Vec<Gateway>,
    pub exits: Vec<ExitNode>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoRoute {
    EmptyLayer,
    NoGateway,
}

impl Topology {
    pub fn check(&self) -> Result<(), NoRoute> {
        if self.layers.iter().any(Vec::is_empty) {
            return Err(NoRoute::EmptyLayer);
        }
        if self.gateways.is_empty() {
            return Err(NoRoute::NoGateway);
        }
        Ok(())
    }

    pub fn rotation(&self) -> Rotation {
        Rotation::of(self.rotation)
    }

    pub fn gateway(&self, identity: &[u8; KEY_LEN]) -> Result<&Gateway, NoRoute> {
        let mut gateways = self.gateways.iter();
        gateways
            .find(|gateway| gateway.identity == *identity)
            .ok_or(NoRoute::NoGateway)
    }

    pub fn random_gateway(&self, rng: &mut Drbg) -> Result<&Gateway, NoRoute> {
        if self.gateways.is_empty() {
            return Err(NoRoute::NoGateway);
        }
        let index = rng.index(self.gateways.len());
        self.gateways.get(index).ok_or(NoRoute::NoGateway)
    }

    pub fn route_to(&self, rng: &mut Drbg, last: Hop) -> Result<Route, NoRoute> {
        let [first, second, third] = &self.layers;
        Ok([
            pick(rng, first)?,
            pick(rng, second)?,
            pick(rng, third)?,
            last,
        ])
    }
}

fn pick(rng: &mut Drbg, layer: &[Hop]) -> Result<Hop, NoRoute> {
    if layer.is_empty() {
        return Err(NoRoute::EmptyLayer);
    }
    let index = rng.index(layer.len());
    layer.get(index).copied().ok_or(NoRoute::EmptyLayer)
}
