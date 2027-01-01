use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

use super::abci::ROLES;
use super::epoch::EpochClock;
use super::payload::{self, RECIPIENT_BYTES, SPHINX_KEY_BYTES};
use super::perf::{MIN_PERFORMANCE_PERCENT, Scores};
use super::records::{Identities, Label, Records};

pub const HOSTNAME_BYTES_MAX: usize = 253;

pub const IP_TEXT_BYTES_MAX: usize = 45;

pub const IPS_KEPT: usize = 4;

pub const VERSION_BYTES_MAX: usize = 64;

pub const NODES_MAX: usize = 2048;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Role {
    Entry,
    Layer1,
    Layer2,
    Layer3,
    Exit,
}

impl Role {
    pub const ALL: [Self; ROLES] = [
        Self::Entry,
        Self::Layer1,
        Self::Layer2,
        Self::Layer3,
        Self::Exit,
    ];

    pub fn index(self) -> u8 {
        match self {
            Self::Entry => 0,
            Self::Layer1 => 1,
            Self::Layer2 => 2,
            Self::Layer3 => 3,
            Self::Exit => 4,
        }
    }

    pub fn from_index(index: u8) -> Option<Self> {
        Self::ALL.get(usize::from(index)).copied()
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SupportedModes {
    pub mixnode: bool,
    pub entry: bool,
    pub exit: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub node_id: u32,
    pub role: Role,
    pub identity: [u8; 32],
    pub sphinx_keys: Vec<(u32, [u8; SPHINX_KEY_BYTES])>,
    pub hostname: Option<String>,
    pub ip_addresses: Vec<String>,
    pub mix_port: u16,
    pub ws_port: u16,
    pub wss_port: Option<u16>,
    pub modes: SupportedModes,
    pub version: String,
    pub ip_packet_router: Option<Box<[u8; RECIPIENT_BYTES]>>,
    pub performance_percent: u8,
}

impl Node {
    pub fn sphinx_key(&self, rotation: u32) -> Option<&[u8; SPHINX_KEY_BYTES]> {
        self.sphinx_keys
            .iter()
            .find(|(id, _)| *id == rotation)
            .map(|(_, key)| key)
    }

    pub fn meets_performance(&self) -> bool {
        self.performance_percent >= MIN_PERFORMANCE_PERCENT
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Directory {
    pub height: u64,
    pub performance_height: u64,
    pub clock: EpochClock,
    pub nodes: Vec<Node>,
}

impl Directory {
    pub fn usable(&self, role: Role, now_s: u64) -> impl Iterator<Item = &Node> {
        let rotation = self.clock.rotation_at(self.clock.epoch_at(now_s));
        self.nodes.iter().filter(move |node| {
            node.role == role && node.meets_performance() && node.sphinx_key(rotation).is_some()
        })
    }

    pub fn node(&self, node_id: u32) -> Option<&Node> {
        let at = self
            .nodes
            .binary_search_by_key(&node_id, |n| n.node_id)
            .ok()?;
        self.nodes.get(at)
    }
}

fn port(value: u32) -> u16 {
    u16::try_from(value).unwrap_or(u16::MAX)
}

fn bounded(text: &str, max: usize) -> Option<String> {
    (text.len() <= max).then(|| String::from(text))
}

fn sphinx_keys(records: &Records, node_id: u32, rotations: [u32; 2]) -> Vec<(u32, [u8; 32])> {
    let mut out = Vec::new();
    let Some(keys) = records
        .find(node_id, Label::SphinxKeys)
        .and_then(|d| payload::sphinx_keys(d).ok())
    else {
        return out;
    };
    for rotation in rotations {
        let key = keys
            .key_for(rotation)
            .and_then(|k| <[u8; 32]>::try_from(k).ok());
        if let Some(key) = key {
            out.push((rotation, key));
        }
    }
    out
}

fn ip_packet_router(records: &Records, node_id: u32) -> Option<Box<[u8; RECIPIENT_BYTES]>> {
    let data = records.find(node_id, Label::ServiceProviders)?;
    let address = payload::service_providers(data).ok()?.ip_packet_router?;
    let fixed: [u8; RECIPIENT_BYTES] = address.try_into().ok()?;
    Some(Box::new(fixed))
}

pub struct Inputs<'a> {
    pub records: &'a Records,
    pub identities: &'a Identities,
    pub scores: &'a Scores,
    pub roles: &'a [Vec<u32>; ROLES],
    pub clock: EpochClock,
}

fn build_node(inputs: &Inputs<'_>, node_id: u32, role: Role) -> Option<Node> {
    let rotation = inputs.clock.rotation();
    let sphinx_keys = sphinx_keys(
        inputs.records,
        node_id,
        [rotation, rotation.saturating_add(1)],
    );
    if !dir_canary!("dir-keep-keyless-node") {
        sphinx_keys.first().filter(|(id, _)| *id == rotation)?;
    }
    let identity = *inputs.identities.get(node_id)?;
    let info =
        payload::node_information(inputs.records.find(node_id, Label::NodeInformation)?).ok()?;
    let ports = info.ports.unwrap_or_default();
    let modes = info.modes.unwrap_or_default();
    let ip_addresses = info
        .ip_addresses
        .iter()
        .filter_map(|ip| bounded(ip, IP_TEXT_BYTES_MAX))
        .take(IPS_KEPT)
        .collect();
    Some(Node {
        node_id,
        role,
        identity,
        sphinx_keys,
        hostname: info
            .hostname
            .filter(|h| !h.is_empty())
            .and_then(|h| bounded(h, HOSTNAME_BYTES_MAX))
            .filter(|h| !h.is_empty()),
        ip_addresses,
        mix_port: port(ports.mix),
        ws_port: port(ports.ws),
        wss_port: ports.wss.map(port),
        modes: SupportedModes {
            mixnode: modes.mixnode,
            entry: modes.entry,
            exit: modes.exit,
        },
        version: bounded(info.binary_version, VERSION_BYTES_MAX).unwrap_or_default(),
        ip_packet_router: (role == Role::Exit)
            .then(|| ip_packet_router(inputs.records, node_id))
            .flatten(),
        performance_percent: inputs.scores.percent(node_id).unwrap_or(0),
    })
}

pub fn build(inputs: &Inputs<'_>, height: u64, performance_height: u64) -> Directory {
    let mut nodes = Vec::new();
    for (role, ids) in Role::ALL.iter().zip(inputs.roles.iter()) {
        for &node_id in ids.iter().take(NODES_MAX) {
            if let Some(node) = build_node(inputs, node_id, *role) {
                nodes.push(node);
            }
        }
    }
    nodes.sort_unstable_by_key(|n| n.node_id);
    nodes.dedup_by_key(|n| n.node_id);
    Directory {
        height,
        performance_height,
        clock: inputs.clock,
        nodes,
    }
}
