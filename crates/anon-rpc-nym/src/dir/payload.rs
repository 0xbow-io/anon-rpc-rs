use alloc::vec::Vec;

use super::proto::{self, Malformed, Value, for_each_field};

pub const SPHINX_ENTRIES_MAX: usize = 16;

pub const SPHINX_KEY_BYTES: usize = 32;

pub const RECIPIENT_BYTES: usize = 96;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SphinxKeys<'a> {
    pub keys: Vec<(u32, &'a [u8])>,
}

impl<'a> SphinxKeys<'a> {
    pub fn key_for(&self, rotation: u32) -> Option<&'a [u8]> {
        self.keys
            .iter()
            .find(|(id, _)| *id == rotation)
            .map(|(_, key)| *key)
    }
}

fn map_entry(bytes: &[u8]) -> proto::Result<(u32, &[u8])> {
    let (mut key, mut value) = (0u32, &[][..]);
    for_each_field(bytes, bytes.len(), |number, field| {
        match number {
            1 => key = field.uint32()?,
            2 => value = field.bytes()?,
            _ => {}
        }
        Ok(())
    })?;
    Ok((key, value))
}

pub fn sphinx_keys(bytes: &[u8]) -> proto::Result<SphinxKeys<'_>> {
    let mut out = SphinxKeys::default();
    for_each_field(bytes, bytes.len(), |number, field| {
        if number != 1 {
            return Ok(());
        }
        let (key, value) = map_entry(field.bytes()?)?;
        if let Some(slot) = out.keys.iter_mut().find(|(id, _)| *id == key) {
            slot.1 = value;
        } else if out.keys.len() == SPHINX_ENTRIES_MAX {
            return Err(Malformed);
        } else {
            out.keys.push((key, value));
        }
        Ok(())
    })?;
    out.keys.sort_unstable_by_key(|(id, _)| *id);
    Ok(out)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ports {
    pub verloc: u32,
    pub mix: u32,
    pub ws: u32,
    pub wss: Option<u32>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the four independent mode flags of the node's protobuf"
)]
pub struct Modes {
    pub mixnode: bool,
    pub entry: bool,
    pub exit: bool,
    pub wireguard: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NodeInformation<'a> {
    pub binary_version: &'a str,
    pub hostname: Option<&'a str>,
    pub ip_addresses: Vec<&'a str>,
    pub cosmos_address: &'a str,
    pub location: Option<&'a str>,
    pub ports: Option<Ports>,
    pub modes: Option<Modes>,
    pub noise_key: &'a [u8],
    pub accepted_terms: bool,
}

fn merge_ports(bytes: &[u8], ports: &mut Ports) -> proto::Result<()> {
    for_each_field(bytes, bytes.len(), |number, field| {
        match number {
            1 => ports.verloc = field.uint32()?,
            2 => ports.mix = field.uint32()?,
            3 => ports.ws = field.uint32()?,
            4 => ports.wss = Some(field.uint32()?),
            _ => {}
        }
        Ok(())
    })
}

fn merge_modes(bytes: &[u8], modes: &mut Modes) -> proto::Result<()> {
    for_each_field(bytes, bytes.len(), |number, field| {
        match number {
            1 => modes.mixnode = field.bool()?,
            2 => modes.entry = field.bool()?,
            3 => modes.exit = field.bool()?,
            4 => modes.wireguard = field.bool()?,
            _ => {}
        }
        Ok(())
    })
}

fn information_field<'a>(
    out: &mut NodeInformation<'a>,
    number: u32,
    field: Value<'a>,
) -> proto::Result<()> {
    match number {
        1 => out.binary_version = field.string()?,
        2 => out.hostname = Some(field.string()?),
        3 => out.ip_addresses.push(field.string()?),
        4 => out.cosmos_address = field.string()?,
        5 => out.location = Some(field.string()?),
        6 => merge_ports(field.bytes()?, out.ports.get_or_insert_default())?,
        7 => merge_modes(field.bytes()?, out.modes.get_or_insert_default())?,
        8 => out.noise_key = field.bytes()?,
        9 => out.accepted_terms = field.bool()?,
        _ => {}
    }
    Ok(())
}

pub fn node_information(bytes: &[u8]) -> proto::Result<NodeInformation<'_>> {
    let mut out = NodeInformation::default();
    for_each_field(bytes, bytes.len(), |number, field| {
        information_field(&mut out, number, field)
    })?;
    Ok(out)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ServiceProviders<'a> {
    pub network_requester: Option<&'a [u8]>,
    pub ip_packet_router: Option<&'a [u8]>,
}

fn merge_address<'a>(bytes: &'a [u8], address: &mut &'a [u8]) -> proto::Result<()> {
    for_each_field(bytes, bytes.len(), |number, field| {
        if number == 1 {
            *address = field.bytes()?;
        }
        Ok(())
    })
}

pub fn service_providers(bytes: &[u8]) -> proto::Result<ServiceProviders<'_>> {
    let mut out = ServiceProviders::default();
    for_each_field(bytes, bytes.len(), |number, field| {
        match number {
            1 => merge_address(
                field.bytes()?,
                out.network_requester.get_or_insert_default(),
            )?,
            2 => merge_address(field.bytes()?, out.ip_packet_router.get_or_insert_default())?,
            _ => {}
        }
        Ok(())
    })?;
    Ok(out)
}
