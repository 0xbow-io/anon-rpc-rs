use alloc::vec::Vec;

use crate::abi::ADDRESS_LEN;
use crate::directory::Node;
use crate::kind::{Error, Kind};
use crate::rng::Drbg;
use crate::sphinx::Hop;
use crate::topology::{LAYER_ENTRY, LAYER_EXIT, LAYER_MIX};

pub const AVOID_MAX: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    pub entry: usize,
    pub mix: usize,
    pub exit: usize,
    pub mix_back: usize,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Avoid {
    addresses: Vec<[u8; ADDRESS_LEN]>,
}

impl Avoid {
    pub fn add(&mut self, address: [u8; ADDRESS_LEN]) {
        if self.addresses.contains(&address) {
            return;
        }
        if self.addresses.len() >= AVOID_MAX {
            self.addresses.remove(0);
        }
        self.addresses.push(address);
    }

    pub fn contains(&self, address: &[u8; ADDRESS_LEN]) -> bool {
        self.addresses.contains(address)
    }

    pub fn list(&self) -> &[[u8; ADDRESS_LEN]] {
        &self.addresses
    }
}

pub fn usable(node: &Node, layer: u8) -> bool {
    node.eligible
        && node.member.layer == layer
        && (layer != LAYER_EXIT || node.member.tunnel)
        && (layer != LAYER_ENTRY || node.member.ingress_host().is_some())
}

fn pick(nodes: &[Node], layer: u8, avoid: &Avoid, rng: &mut Drbg) -> Option<usize> {
    let choices: Vec<usize> = nodes
        .iter()
        .enumerate()
        .filter(|(_, node)| usable(node, layer) && !avoid.contains(&node.member.address))
        .map(|(at, _)| at)
        .collect();
    let count = u64::try_from(choices.len())
        .ok()
        .filter(|count| *count > 0)?;
    let at = usize::try_from(rng.below(count)).ok()?;
    choices.get(at).copied()
}

pub fn choose_exit(nodes: &[Node], avoid: &Avoid, rng: &mut Drbg) -> Result<usize, Error> {
    pick(nodes, LAYER_EXIT, avoid, rng)
        .or_else(|| pick(nodes, LAYER_EXIT, &Avoid::default(), rng))
        .ok_or(Error::new(
            Kind::ExitUnavailable,
            "no tunnel exit is online in the directory",
        ))
}

pub fn choose_gateway(
    nodes: &[Node],
    exit: usize,
    avoid: &Avoid,
    rng: &mut Drbg,
) -> Result<Route, Error> {
    let none = Avoid::default();
    let entry = pick(nodes, LAYER_ENTRY, avoid, rng)
        .or_else(|| pick(nodes, LAYER_ENTRY, &none, rng))
        .ok_or(Error::new(
            Kind::GatewayUnavailable,
            "no entry gateway is online in the directory",
        ))?;
    let mix = pick(nodes, LAYER_MIX, avoid, rng)
        .or_else(|| pick(nodes, LAYER_MIX, &none, rng))
        .ok_or(Error::new(
            Kind::DirectoryStale,
            "no mix is online in the directory",
        ))?;
    let mix_back = pick(nodes, LAYER_MIX, avoid, rng)
        .or_else(|| pick(nodes, LAYER_MIX, &none, rng))
        .unwrap_or(mix);
    Ok(Route {
        entry,
        mix,
        exit,
        mix_back,
    })
}

pub fn hop(nodes: &[Node], at: usize) -> Option<Hop<'_>> {
    let node = nodes.get(at)?;
    Some(Hop {
        key: &node.member.sphinx_key,
        address: node.member.url.as_bytes(),
    })
}

impl Route {
    pub fn forward<'a>(&self, nodes: &'a [Node]) -> Option<[Hop<'a>; 3]> {
        Some([
            hop(nodes, self.entry)?,
            hop(nodes, self.mix)?,
            hop(nodes, self.exit)?,
        ])
    }

    pub fn back<'a>(&self, nodes: &'a [Node]) -> Option<[Hop<'a>; 2]> {
        Some([hop(nodes, self.mix_back)?, hop(nodes, self.entry)?])
    }
}
