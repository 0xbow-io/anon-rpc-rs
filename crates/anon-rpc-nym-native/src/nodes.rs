use std::net::{IpAddr, SocketAddr};

use anon_rpc_nym::address::{Recipient, node_address};
use anon_rpc_nym::dir::directory::{Directory, Node, Role};
use anon_rpc_nym::route::{Entry, ExitNode, Gateway, Topology};
use anon_rpc_nym::sphinx::Hop;

const IPR_V9: (u32, u32) = (1, 30);
const IPR_V10: (u32, u32) = (1, 37);

pub(crate) fn topology(directory: &Directory, now_s: u64) -> Topology {
    let clock = &directory.clock;
    let rotation = clock.rotation_at(clock.epoch_at(now_s));
    let hops = |role| {
        let nodes = directory.usable(role, now_s);
        nodes.filter_map(|node| hop(node, rotation)).collect()
    };
    let gateways = [Role::Entry, Role::Exit].into_iter();
    let gateways = gateways.flat_map(|role| directory.usable(role, now_s));
    Topology {
        rotation,
        layers: [hops(Role::Layer1), hops(Role::Layer2), hops(Role::Layer3)],
        gateways: gateways
            .filter_map(|node| gateway(node, rotation))
            .collect(),
        exits: directory
            .usable(Role::Exit, now_s)
            .filter_map(exit)
            .collect(),
    }
}

fn hop(node: &Node, rotation: u32) -> Option<Hop> {
    let mut addresses = node.ip_addresses.iter();
    let address = addresses.find_map(|text| text.parse::<IpAddr>().ok())?;
    Some(Hop {
        address: node_address(SocketAddr::new(address, node.mix_port)),
        key: *node.sphinx_key(rotation)?,
    })
}

fn gateway(node: &Node, rotation: u32) -> Option<Gateway> {
    let host = node.hostname.clone();
    let host = host.or_else(|| node.ip_addresses.first().cloned());
    let entry = host.filter(|_| node.role == Role::Entry).map(|host| Entry {
        wss_port: node.wss_port.filter(|_| node.hostname.is_some()),
        ws_port: node.ws_port,
        host,
    });
    Some(Gateway {
        identity: node.identity,
        hop: hop(node, rotation)?,
        entry,
    })
}

fn release(version: &str) -> Option<(u32, u32)> {
    let mut parts = version.split('.');
    Some((parts.next()?.parse().ok()?, parts.next()?.parse().ok()?))
}

fn exit(node: &Node) -> Option<ExitNode> {
    let release = release(&node.version).filter(|release| *release >= IPR_V9)?;
    let recipient = Recipient::from_bytes(node.ip_packet_router.as_deref()?);
    (recipient.gateway == node.identity).then_some(ExitNode {
        recipient,
        reports_mtu: release >= IPR_V10,
        weight: node.performance_percent,
    })
}
