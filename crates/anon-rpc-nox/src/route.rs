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

#[expect(
    clippy::manual_map,
    reason = "Aeneas has no model of Option::copied; the match extracts"
)]
fn pick(nodes: &[Node], layer: u8, avoid: &Avoid, random: &mut Drbg) -> Option<usize> {
    let mut choices = Vec::new();
    let mut at = 0;
    // Bound: one turn for each node of the directory.
    while at < nodes.len() {
        if let Some(node) = nodes.get(at)
            && usable(node, layer)
            && !avoid.contains(&node.member.address)
        {
            choices.push(at);
        }
        at += 1;
    }
    if choices.is_empty() {
        return None;
    }
    let count = u64::try_from(choices.len()).ok()?;
    let at = usize::try_from(random.below(count)).ok()?;
    match choices.get(at) {
        Some(at) => Some(*at),
        None => None,
    }
}

fn pick_or_any(nodes: &[Node], layer: u8, avoid: &Avoid, random: &mut Drbg) -> Option<usize> {
    match pick(nodes, layer, avoid, random) {
        Some(at) => Some(at),
        None => pick(nodes, layer, &Avoid::default(), random),
    }
}

pub fn choose_exit(nodes: &[Node], avoid: &Avoid, random: &mut Drbg) -> Result<usize, Error> {
    pick_or_any(nodes, LAYER_EXIT, avoid, random).ok_or(Error::new(
        Kind::ExitUnavailable,
        "no tunnel exit is online in the directory",
    ))
}

pub fn choose_gateway(
    nodes: &[Node],
    exit: usize,
    avoid: &Avoid,
    random: &mut Drbg,
) -> Result<Route, Error> {
    let entry = pick_or_any(nodes, LAYER_ENTRY, avoid, random).ok_or(Error::new(
        Kind::GatewayUnavailable,
        "no entry gateway is online in the directory",
    ))?;
    let mix = pick_or_any(nodes, LAYER_MIX, avoid, random).ok_or(Error::new(
        Kind::DirectoryStale,
        "no mix is online in the directory",
    ))?;
    let mix_back = pick_or_any(nodes, LAYER_MIX, avoid, random).unwrap_or(mix);
    Ok(Route {
        entry,
        mix,
        exit,
        mix_back,
    })
}

pub fn change_mixes(nodes: &[Node], route: Route, random: &mut Drbg) -> Route {
    let mut avoid = Avoid::default();
    for at in [route.mix, route.mix_back] {
        if let Some(node) = nodes.get(at) {
            avoid.add(node.member.address);
        }
    }
    let mix = pick_or_any(nodes, LAYER_MIX, &avoid, random).unwrap_or(route.mix);
    let mix_back = pick_or_any(nodes, LAYER_MIX, &avoid, random).unwrap_or(mix);
    Route {
        mix,
        mix_back,
        ..route
    }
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
