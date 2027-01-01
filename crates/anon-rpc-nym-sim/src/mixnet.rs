use std::collections::BTreeMap;
use std::net::SocketAddr;
use std::sync::Arc;

use anon_rpc_nym::address::node_address;
use anon_rpc_nym::packet::{ACK_LEN, Rotation};
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::route::{self, Entry, ExitNode, Topology};
use anon_rpc_nym::sphinx::Hop;

use crate::exit::{Exit, Manner};
use crate::mixnode::{Peeled, peel};

pub const MS: u64 = 1_000_000;
pub const SECOND: u64 = 1_000 * MS;
const MIXES: usize = 6;
pub const GATEWAYS: usize = 3;
pub const EXITS: usize = 3;
pub const ROTATION: u32 = 540;
pub const HOP_MS: u64 = 5;
const RTO_MS_MIN: u64 = 1_000;
const RTO_HOPS: u64 = 25;

#[derive(Clone, Copy, Debug)]
pub struct Faults {
    pub loss_per_mille: u64,
    pub duplicate_per_mille: u64,
    pub jitter_ms: u64,
    pub hop_ms: u64,
    pub acks_end_at: u64,
    pub patient_server: bool,
}

impl Faults {
    fn rto_ms(&self) -> u64 {
        if self.patient_server {
            return 60 * RTO_MS_MIN;
        }
        RTO_MS_MIN.max(self.hop_ms * RTO_HOPS)
    }
}

impl Default for Faults {
    fn default() -> Self {
        Self {
            loss_per_mille: 0,
            duplicate_per_mille: 0,
            jitter_ms: 0,
            hop_ms: HOP_MS,
            acks_end_at: u64::MAX,
            patient_server: false,
        }
    }
}

struct Node {
    address: [u8; 32],
    keys: [[u8; 32]; 2],
}

struct Flight {
    node: [u8; 32],
    rotation: u8,
    packet: Vec<u8>,
}

pub struct Delivery {
    pub gateway: usize,
    pub client: [u8; 32],
    pub payload: Vec<u8>,
}

pub struct Mixnet {
    rng: Drbg,
    faults: Faults,
    now: u64,
    nodes: Vec<Node>,
    gateways: Vec<[u8; 32]>,
    pub gateway_seeds: Vec<[u8; 32]>,
    pub exits: Vec<Exit>,
    pub topology: Arc<Topology>,
    flights: BTreeMap<(u64, u64), Flight>,
    order: u64,
    deliveries: Vec<Delivery>,
}

impl Mixnet {
    pub fn new(
        rng: &mut Drbg,
        server: SocketAddr,
        manners: [Manner; EXITS],
        faults: Faults,
    ) -> Self {
        let nodes: Vec<Node> = (0..MIXES + GATEWAYS)
            .zip(1u8..)
            .map(|(_, host)| Node {
                address: node_address(SocketAddr::from(([10, 1, 0, host], 1789))),
                keys: [rng.array(), rng.array()],
            })
            .collect();
        let gateway_seeds: Vec<[u8; 32]> = (0..GATEWAYS).map(|_| rng.array()).collect();
        let gateways: Vec<[u8; 32]> = gateway_seeds
            .iter()
            .map(|seed| *ed25519::SigningKey::from_seed(seed).public_key())
            .collect();
        let exits: Vec<Exit> = (0..EXITS)
            .map(|index| {
                let home = gateways[index % GATEWAYS];
                let mut exit = Exit::new(rng, home, server, rng_seed(index), faults.rto_ms());
                exit.manner = manners[index];
                exit
            })
            .collect();
        let topology = Arc::new(topology(&nodes, &gateways, &exits, ROTATION));
        Self {
            rng: Drbg::new(&rng.array()),
            faults,
            now: 0,
            nodes,
            gateways,
            gateway_seeds,
            exits,
            topology,
            flights: BTreeMap::new(),
            order: 0,
            deliveries: Vec::new(),
        }
    }

    pub fn rotate(&mut self) -> Arc<Topology> {
        let next = topology(&self.nodes, &self.gateways, &self.exits, ROTATION + 1);
        self.topology = Arc::new(next);
        let fresh = self.topology.rotation().byte();
        self.exits.iter_mut().for_each(|exit| exit.rotate(fresh));
        Arc::clone(&self.topology)
    }

    pub fn retire(&mut self) {
        for node in &mut self.nodes {
            node.keys[0] = [9; 32];
        }
    }

    fn send(&mut self, delay: u64, node: [u8; 32], rotation: u8, packet: &[u8]) {
        if self.rng.below(1_000) < self.faults.loss_per_mille {
            return;
        }
        let twice = self.rng.below(1_000) < self.faults.duplicate_per_mille;
        for _ in 0..if twice { 2 } else { 1 } {
            let jitter = self.rng.below(self.faults.jitter_ms * MS + 1);
            self.order += 1;
            let flight = Flight {
                node,
                rotation,
                packet: packet.to_vec(),
            };
            let at = self.now + delay + self.faults.hop_ms * MS + jitter;
            self.flights.insert((at, self.order), flight);
        }
    }

    pub fn accept(&mut self, packet: &[u8], now: u64) {
        self.now = now;
        assert_eq!(packet[0], 0, "a mix packet");
        let len = if packet[2] == 4 { 7 } else { 19 };
        let mut node = [0u8; 32];
        node[..len].copy_from_slice(&packet[2..2 + len]);
        self.send(0, node, packet[1], &packet[2 + len..]);
    }

    pub fn advance(&mut self, now: u64) -> Vec<Delivery> {
        self.now = now;
        while let Some(entry) = self.flights.first_entry() {
            if entry.key().0 > now {
                break;
            }
            let flight = entry.remove();
            self.at_node(&flight);
        }
        for index in 0..self.exits.len() {
            for sent in self.exits[index].poll(now) {
                self.send(0, sent.first, sent.rotation, &sent.packet);
            }
        }
        std::mem::take(&mut self.deliveries)
    }

    pub fn next_at(&self) -> u64 {
        let flights = self.flights.first_key_value();
        let flight = flights.map_or(u64::MAX, |((at, _), _)| *at);
        let peers = self.exits.iter();
        let peers = peers.map(|exit| exit.next_deadline().max(self.now + MS));
        peers.fold(flight, u64::min)
    }

    fn at_node(&mut self, flight: &Flight) {
        let mut nodes = self.nodes.iter();
        let node = nodes.position(|node| node.address == flight.node);
        let node = node.expect("the packet names a node");
        let parity = usize::from(flight.rotation == Rotation::Odd.byte());
        match peel(&self.nodes[node].keys[parity], &flight.packet) {
            None => {}
            Some(Peeled::Forward {
                next,
                delay_nanos,
                packet,
            }) => self.send(delay_nanos, next, flight.rotation, &packet),
            Some(Peeled::Final {
                destination,
                plaintext,
            }) => self.at_home(node - MIXES, flight.rotation, destination, &plaintext),
        }
    }

    fn at_home(&mut self, gateway: usize, rotation: u8, client: [u8; 32], plaintext: &[u8]) {
        let (ack, payload) = if plaintext.len() < ACK_LEN {
            (&[][..], plaintext)
        } else {
            plaintext.split_at(ACK_LEN)
        };
        let mut exits = self.exits.iter_mut();
        match exits.find(|exit| exit.recipient.identity == client) {
            Some(exit) => exit.receive(payload, self.now),
            None => self.deliveries.push(Delivery {
                gateway,
                client,
                payload: payload.to_vec(),
            }),
        }
        let len = match ack.first() {
            Some(4) => 7,
            Some(6) => 19,
            _ => return,
        };
        let mut node = [0u8; 32];
        node[..len].copy_from_slice(&ack[..len]);
        let kept = self.now < self.faults.acks_end_at;
        if kept && self.nodes.iter().any(|known| known.address == node) {
            self.send(0, node, rotation, &ack[19..]);
        }
    }
}

fn rng_seed(index: usize) -> u64 {
    0x9e37 + index as u64
}

fn topology(nodes: &[Node], gateways: &[[u8; 32]], exits: &[Exit], rotation: u32) -> Topology {
    let hop = |index: usize| Hop {
        address: nodes[index].address,
        key: x25519::x25519_base(&nodes[index].keys[(rotation % 2) as usize]),
    };
    let gateways = gateways.iter().enumerate();
    Topology {
        rotation,
        layers: [0, 1, 2].map(|layer| vec![hop(2 * layer), hop(2 * layer + 1)]),
        gateways: gateways
            .map(|(index, identity)| route::Gateway {
                identity: *identity,
                hop: hop(MIXES + index),
                entry: Some(Entry {
                    host: gateway_host(index),
                    wss_port: None,
                    ws_port: 9000,
                }),
            })
            .collect(),
        exits: exits
            .iter()
            .map(|exit| ExitNode {
                recipient: exit.recipient,
                reports_mtu: true,
                weight: 100,
            })
            .collect(),
    }
}

pub fn gateway_host(index: usize) -> String {
    format!("gateway-{index}.example")
}
