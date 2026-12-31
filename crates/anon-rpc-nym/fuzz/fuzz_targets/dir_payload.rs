#![no_main]

use std::collections::BTreeMap;

use anon_rpc_nym::dir::payload;
use libfuzzer_sys::fuzz_target;
use prost::Message;

#[derive(Clone, PartialEq, Message)]
struct SphinxKeys {
    #[prost(btree_map = "uint32, bytes", tag = "1")]
    keys: BTreeMap<u32, Vec<u8>>,
}

#[derive(Clone, PartialEq, Message)]
struct NodePorts {
    #[prost(uint32, tag = "1")]
    verloc: u32,
    #[prost(uint32, tag = "2")]
    mix: u32,
    #[prost(uint32, tag = "3")]
    ws: u32,
    #[prost(uint32, optional, tag = "4")]
    wss: Option<u32>,
}

#[derive(Clone, PartialEq, Message)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the upstream message's four mode flags"
)]
struct NodeModes {
    #[prost(bool, tag = "1")]
    mixnode: bool,
    #[prost(bool, tag = "2")]
    entry: bool,
    #[prost(bool, tag = "3")]
    exit: bool,
    #[prost(bool, tag = "4")]
    wireguard: bool,
}

#[derive(Clone, PartialEq, Message)]
struct NodeInformation {
    #[prost(string, tag = "1")]
    binary_version: String,
    #[prost(string, optional, tag = "2")]
    hostname: Option<String>,
    #[prost(string, repeated, tag = "3")]
    ip_addresses: Vec<String>,
    #[prost(string, tag = "4")]
    cosmos_address: String,
    #[prost(string, optional, tag = "5")]
    location: Option<String>,
    #[prost(message, optional, tag = "6")]
    ports: Option<NodePorts>,
    #[prost(message, optional, tag = "7")]
    modes: Option<NodeModes>,
    #[prost(bytes, tag = "8")]
    noise_key: Vec<u8>,
    #[prost(bool, tag = "9")]
    accepted_terms: bool,
}

#[derive(Clone, PartialEq, Message)]
struct Address {
    #[prost(bytes, tag = "1")]
    address: Vec<u8>,
}

#[derive(Clone, PartialEq, Message)]
struct ServiceProviders {
    #[prost(message, optional, tag = "1")]
    network_requester: Option<Address>,
    #[prost(message, optional, tag = "2")]
    internet_packet_router: Option<Address>,
}

fn varint(data: &mut &[u8]) -> Option<u64> {
    let mut value = 0u64;
    for shift in (0..70).step_by(7) {
        let (&byte, rest) = data.split_first()?;
        *data = rest;
        value |= u64::from(byte & 0x7f).checked_shl(shift).unwrap_or(0);
        if byte < 0x80 {
            return Some(value);
        }
    }
    None
}

fn scan(mut data: &[u8], children: &mut Vec<Vec<u8>>, tags: &mut Vec<u64>) -> bool {
    // Bound: each turn consumes at least the tag byte of `data`.
    while !data.is_empty() {
        let Some(tag) = varint(&mut data) else {
            return false;
        };
        tags.push(tag);
        let width = match tag & 7 {
            3 | 4 => return true,
            0 => match varint(&mut data) {
                Some(_) => 0,
                None => return false,
            },
            1 => 8,
            5 => 4,
            2 => match varint(&mut data).and_then(|len| usize::try_from(len).ok()) {
                Some(len) => {
                    children.push(data.get(..len).unwrap_or_default().to_vec());
                    len
                }
                None => return false,
            },
            _ => return false,
        };
        let Some(rest) = data.get(width..) else {
            return false;
        };
        data = rest;
    }
    false
}

fn has_group(data: &[u8]) -> bool {
    let (mut children, mut grandchildren, mut tags) = (Vec::new(), Vec::new(), Vec::new());
    scan(data, &mut children, &mut tags)
        || children
            .iter()
            .any(|child| scan(child, &mut grandchildren, &mut tags))
}

fn map_wire_mismatch(data: &[u8]) -> bool {
    let mut tags = Vec::new();
    scan(data, &mut Vec::new(), &mut tags);
    tags.iter().any(|tag| tag >> 3 == 1 && tag & 7 != 2)
}

fn sphinx(data: &[u8]) {
    let ours = payload::sphinx_keys(data);
    let Ok(theirs) = SphinxKeys::decode(data) else {
        assert!(ours.is_err(), "accepted sphinx keys prost rejects");
        return;
    };
    let Ok(ours) = ours else {
        let excused = theirs.keys.len() > payload::SPHINX_ENTRIES_MAX
            || has_group(data)
            || map_wire_mismatch(data);
        assert!(excused, "rejected sphinx keys prost accepts");
        return;
    };
    let ours: BTreeMap<u32, Vec<u8>> = ours
        .keys
        .iter()
        .map(|(id, key)| (*id, key.to_vec()))
        .collect();
    assert_eq!(ours, theirs.keys);
}

fn information(data: &[u8]) {
    let ours = payload::node_information(data);
    let Ok(theirs) = NodeInformation::decode(data) else {
        assert!(ours.is_err(), "accepted node information prost rejects");
        return;
    };
    let Ok(ours) = ours else {
        assert!(has_group(data), "rejected node information prost accepts");
        return;
    };
    assert_eq!(ours.binary_version, theirs.binary_version);
    assert_eq!(ours.hostname, theirs.hostname.as_deref());
    assert_eq!(
        ours.ip_addresses,
        theirs
            .ip_addresses
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
    );
    assert_eq!(ours.cosmos_address, theirs.cosmos_address);
    assert_eq!(ours.location, theirs.location.as_deref());
    let ports = theirs.ports.map(|p| payload::Ports {
        verloc: p.verloc,
        mix: p.mix,
        ws: p.ws,
        wss: p.wss,
    });
    assert_eq!(ours.ports, ports);
    let modes = theirs.modes.map(|m| payload::Modes {
        mixnode: m.mixnode,
        entry: m.entry,
        exit: m.exit,
        wireguard: m.wireguard,
    });
    assert_eq!(ours.modes, modes);
    assert_eq!(ours.noise_key, theirs.noise_key.as_slice());
    assert_eq!(ours.accepted_terms, theirs.accepted_terms);
}

fn providers(data: &[u8]) {
    let ours = payload::service_providers(data);
    let Ok(theirs) = ServiceProviders::decode(data) else {
        assert!(ours.is_err(), "accepted service providers prost rejects");
        return;
    };
    let Ok(ours) = ours else {
        assert!(has_group(data), "rejected service providers prost accepts");
        return;
    };
    assert_eq!(
        ours.network_requester,
        theirs
            .network_requester
            .as_ref()
            .map(|a| a.address.as_slice())
    );
    assert_eq!(
        ours.ip_packet_router,
        theirs
            .internet_packet_router
            .as_ref()
            .map(|a| a.address.as_slice())
    );
}

fuzz_target!(|input: &[u8]| {
    let Some((&which, data)) = input.split_first() else {
        return;
    };
    match which % 3 {
        0 => sphinx(data),
        1 => information(data),
        _ => providers(data),
    }
});
