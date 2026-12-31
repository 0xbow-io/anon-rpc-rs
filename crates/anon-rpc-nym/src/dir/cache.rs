use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

use super::directory::{
    Directory, HOSTNAME_BYTES_MAX, IP_TEXT_BYTES_MAX, IPS_KEPT, NODES_MAX, Node, Role,
    SupportedModes, VERSION_BYTES_MAX,
};
use super::epoch::EpochClock;
use super::error::DirError;
use super::hash::blake3_32;
use super::payload::RECIPIENT_BYTES;

pub const CACHE_MAGIC: &[u8; 8] = b"nymdir\0\0";

pub const CACHE_VERSION: u16 = 1;

pub const CACHE_BYTES_MAX: usize = 1024 * 1024;

pub const SPHINX_KEYS_KEPT: usize = 2;

const HEADER_BYTES: usize = 8 + 2 + 4;

const CHECKSUM_BYTES: usize = 32;

const WSS_BIT: u8 = 8;

const MODE_BITS: u8 = 0x0f;

fn put_text(out: &mut Vec<u8>, text: &str) {
    let len = u8::try_from(text.len()).unwrap_or(u8::MAX);
    out.push(len);
    out.extend_from_slice(text.as_bytes().get(..usize::from(len)).unwrap_or(&[]));
}

fn put_node(out: &mut Vec<u8>, node: &Node) {
    out.extend_from_slice(&node.node_id.to_le_bytes());
    out.push(node.role.index());
    out.extend_from_slice(&node.identity);
    let keys = node.sphinx_keys.len().min(SPHINX_KEYS_KEPT);
    out.push(u8::try_from(keys).unwrap_or(0));
    for (rotation, key) in node.sphinx_keys.iter().take(keys) {
        out.extend_from_slice(&rotation.to_le_bytes());
        out.extend_from_slice(key);
    }
    put_text(out, node.hostname.as_deref().unwrap_or(""));
    let ips = node.ip_addresses.len().min(IPS_KEPT);
    out.push(u8::try_from(ips).unwrap_or(0));
    for ip in node.ip_addresses.iter().take(ips) {
        put_text(out, ip);
    }
    for port in [node.mix_port, node.ws_port, node.wss_port.unwrap_or(0)] {
        out.extend_from_slice(&port.to_le_bytes());
    }
    let modes = u8::from(node.modes.mixnode)
        | u8::from(node.modes.entry) << 1
        | u8::from(node.modes.exit) << 2
        | u8::from(node.wss_port.is_some()) << 3;
    out.push(modes);
    put_text(out, &node.version);
    match &node.ip_packet_router {
        Some(address) => {
            out.push(1);
            out.extend_from_slice(address.as_slice());
        }
        None => out.push(0),
    }
    out.push(node.performance_percent);
}

pub fn encode(directory: &Directory) -> Vec<u8> {
    let mut body = Vec::new();
    body.extend_from_slice(&directory.height.to_le_bytes());
    body.extend_from_slice(&directory.performance_height.to_le_bytes());
    let clock = &directory.clock;
    body.extend_from_slice(&clock.epoch_id.to_le_bytes());
    body.extend_from_slice(&clock.epoch_start_s.to_le_bytes());
    body.extend_from_slice(&clock.epoch_length_s.to_le_bytes());
    body.extend_from_slice(&clock.rotation_validity_epochs.to_le_bytes());
    body.extend_from_slice(&clock.rotation_initial_epoch.to_le_bytes());
    let nodes = directory.nodes.len().min(NODES_MAX);
    body.extend_from_slice(&u16::try_from(nodes).unwrap_or(0).to_le_bytes());
    for node in directory.nodes.iter().take(nodes) {
        put_node(&mut body, node);
    }
    let mut out = Vec::new();
    out.extend_from_slice(CACHE_MAGIC);
    out.extend_from_slice(&CACHE_VERSION.to_le_bytes());
    out.extend_from_slice(&u32::try_from(body.len()).unwrap_or(u32::MAX).to_le_bytes());
    out.extend_from_slice(&body);
    out.extend_from_slice(&blake3_32(&body));
    out
}

struct Reader<'a> {
    rest: &'a [u8],
}

impl<'a> Reader<'a> {
    fn take(&mut self, len: usize) -> Result<&'a [u8], DirError> {
        if len > self.rest.len() {
            return Err(DirError::CacheDamaged);
        }
        let (head, tail) = self.rest.split_at(len);
        self.rest = tail;
        Ok(head)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], DirError> {
        self.take(N)?.try_into().map_err(|_| DirError::CacheDamaged)
    }

    fn u8(&mut self) -> Result<u8, DirError> {
        self.array::<1>().map(|[byte]| byte)
    }

    fn u16(&mut self) -> Result<u16, DirError> {
        self.array().map(u16::from_le_bytes)
    }

    fn u32(&mut self) -> Result<u32, DirError> {
        self.array().map(u32::from_le_bytes)
    }

    fn u64(&mut self) -> Result<u64, DirError> {
        self.array().map(u64::from_le_bytes)
    }

    fn text(&mut self, max: usize) -> Result<String, DirError> {
        let len = usize::from(self.u8()?);
        if len > max {
            return Err(DirError::CacheDamaged);
        }
        let bytes = self.take(len)?;
        core::str::from_utf8(bytes)
            .map(String::from)
            .map_err(|_| DirError::CacheDamaged)
    }
}

fn read_node(reader: &mut Reader<'_>) -> Result<Node, DirError> {
    let node_id = reader.u32()?;
    let role = Role::from_index(reader.u8()?).ok_or(DirError::CacheDamaged)?;
    let identity = reader.array()?;
    let key_count = usize::from(reader.u8()?);
    if key_count > SPHINX_KEYS_KEPT {
        return Err(DirError::CacheDamaged);
    }
    let mut sphinx_keys = Vec::new();
    for _ in 0..key_count {
        sphinx_keys.push((reader.u32()?, reader.array()?));
    }
    let hostname = Some(reader.text(HOSTNAME_BYTES_MAX)?).filter(|h| !h.is_empty());
    let ip_count = usize::from(reader.u8()?);
    if ip_count > IPS_KEPT {
        return Err(DirError::CacheDamaged);
    }
    let mut ip_addresses = Vec::new();
    for _ in 0..ip_count {
        ip_addresses.push(reader.text(IP_TEXT_BYTES_MAX)?);
    }
    let (mix_port, ws_port, tls_port) = (reader.u16()?, reader.u16()?, reader.u16()?);
    let modes = reader.u8()?;
    if modes & !MODE_BITS != 0 || (modes & WSS_BIT == 0 && tls_port != 0) {
        return Err(DirError::CacheDamaged);
    }
    let version = reader.text(VERSION_BYTES_MAX)?;
    let ip_packet_router = match reader.u8()? {
        0 => None,
        1 => Some(Box::new(reader.array::<RECIPIENT_BYTES>()?)),
        _ => return Err(DirError::CacheDamaged),
    };
    Ok(Node {
        node_id,
        role,
        identity,
        sphinx_keys,
        hostname,
        ip_addresses,
        mix_port,
        ws_port,
        wss_port: (modes & WSS_BIT != 0).then_some(tls_port),
        modes: SupportedModes {
            mixnode: modes & 1 != 0,
            entry: modes & 2 != 0,
            exit: modes & 4 != 0,
        },
        version,
        ip_packet_router,
        performance_percent: reader.u8()?,
    })
}

fn read_body(body: &[u8]) -> Result<Directory, DirError> {
    let mut reader = Reader { rest: body };
    let (height, performance_height) = (reader.u64()?, reader.u64()?);
    let clock = EpochClock {
        epoch_id: reader.u32()?,
        epoch_start_s: reader.u64()?,
        epoch_length_s: reader.u64()?,
        rotation_validity_epochs: reader.u32()?,
        rotation_initial_epoch: reader.u32()?,
    };
    let count = usize::from(reader.u16()?);
    if count > NODES_MAX {
        return Err(DirError::CacheDamaged);
    }
    let mut nodes: Vec<Node> = Vec::new();
    for _ in 0..count {
        let node = read_node(&mut reader)?;
        if nodes
            .last()
            .is_some_and(|last| last.node_id >= node.node_id)
        {
            return Err(DirError::CacheDamaged);
        }
        nodes.push(node);
    }
    if !reader.rest.is_empty() || clock.epoch_length_s == 0 || clock.rotation_validity_epochs == 0 {
        return Err(DirError::CacheDamaged);
    }
    Ok(Directory {
        height,
        performance_height,
        clock,
        nodes,
    })
}

pub fn decode(bytes: &[u8]) -> Result<Directory, DirError> {
    if bytes.len() > CACHE_BYTES_MAX || bytes.len() < HEADER_BYTES + CHECKSUM_BYTES {
        return Err(DirError::CacheDamaged);
    }
    let mut reader = Reader { rest: bytes };
    if reader.take(CACHE_MAGIC.len())? != CACHE_MAGIC {
        return Err(DirError::CacheDamaged);
    }
    if reader.u16()? != CACHE_VERSION {
        return Err(DirError::CacheVersion);
    }
    let len = usize::try_from(reader.u32()?).map_err(|_| DirError::CacheDamaged)?;
    let body = reader.take(len)?;
    let checksum: [u8; CHECKSUM_BYTES] = reader.array()?;
    if !reader.rest.is_empty() || blake3_32(body) != checksum {
        return Err(DirError::CacheDamaged);
    }
    read_body(body)
}
