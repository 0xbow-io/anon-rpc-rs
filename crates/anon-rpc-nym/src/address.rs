use core::net::SocketAddr;

use crate::sphinx::ADDRESS_LEN;

pub const KEY_LEN: usize = 32;
pub const RECIPIENT_LEN: usize = 3 * KEY_LEN;
pub const NODE_LEN_MAX: usize = 19;
const NODE_V4_LEN: usize = 7;
const TYPE_V4: u8 = 4;
const TYPE_V6: u8 = 6;
const BASE58_LEN_MAX: usize = 44;

fn base58_digit(symbol: u8) -> Option<u8> {
    match symbol {
        b'1'..=b'9' => Some(symbol - b'1'),
        b'A'..=b'H' => Some(symbol - b'A' + 9),
        b'J'..=b'N' => Some(symbol - b'J' + 17),
        b'P'..=b'Z' => Some(symbol - b'P' + 22),
        b'a'..=b'k' => Some(symbol - b'a' + 33),
        b'm'..=b'z' => Some(symbol - b'm' + 44),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadAddress;

pub fn decode_key(text: &str) -> Result<[u8; KEY_LEN], BadAddress> {
    if text.is_empty() || text.len() > BASE58_LEN_MAX {
        return Err(BadAddress);
    }
    let mut out = [0u8; KEY_LEN];
    for symbol in text.bytes() {
        let mut carry = u32::from(base58_digit(symbol).ok_or(BadAddress)?);
        for byte in out.iter_mut().rev() {
            carry += u32::from(*byte) * 58;
            let [low, high, ..] = carry.to_le_bytes();
            *byte = low;
            carry = u32::from(high);
        }
        if carry != 0 {
            return Err(BadAddress);
        }
    }
    let zeros = out.iter().take_while(|byte| **byte == 0).count();
    let ones = text.bytes().take_while(|symbol| *symbol == b'1').count();
    (zeros == ones).then_some(out).ok_or(BadAddress)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recipient {
    pub identity: [u8; KEY_LEN],
    pub encryption: [u8; KEY_LEN],
    pub gateway: [u8; KEY_LEN],
}

impl Recipient {
    pub const NOBODY_KEY: [u8; KEY_LEN] = [0; KEY_LEN];

    pub fn parse(text: &str) -> Result<Self, BadAddress> {
        let (client, gateway) = text.split_once('@').ok_or(BadAddress)?;
        let (identity, encryption) = client.split_once('.').ok_or(BadAddress)?;
        Ok(Self {
            identity: decode_key(identity)?,
            encryption: decode_key(encryption)?,
            gateway: decode_key(gateway)?,
        })
    }

    pub fn from_bytes(bytes: &[u8; RECIPIENT_LEN]) -> Self {
        let mut identity = [0u8; KEY_LEN];
        let mut encryption = [0u8; KEY_LEN];
        let mut gateway = [0u8; KEY_LEN];
        let (head, rest) = bytes.split_at(KEY_LEN);
        identity.copy_from_slice(head);
        let (head, rest) = rest.split_at(KEY_LEN);
        encryption.copy_from_slice(head);
        gateway.copy_from_slice(rest);
        Self {
            identity,
            encryption,
            gateway,
        }
    }

    pub fn dropped_at(gateway: [u8; KEY_LEN]) -> Self {
        Self {
            identity: Self::NOBODY_KEY,
            encryption: Self::NOBODY_KEY,
            gateway,
        }
    }

    pub fn matches(&self, bytes: &[u8; RECIPIENT_LEN]) -> bool {
        *self == Self::from_bytes(bytes)
    }
}

pub fn node_address(node: SocketAddr) -> [u8; ADDRESS_LEN] {
    let mut out = [0u8; ADDRESS_LEN];
    let mut writer = crate::wire::Writer::new(&mut out);
    match node {
        SocketAddr::V4(v4) => {
            writer.put(&[TYPE_V4]);
            writer.put(&v4.port().to_be_bytes());
            writer.put(&v4.ip().octets());
        }
        SocketAddr::V6(v6) => {
            writer.put(&[TYPE_V6]);
            writer.put(&v6.port().to_be_bytes());
            writer.put(&v6.ip().octets());
        }
    }
    out
}

pub fn trimmed(node: &[u8; ADDRESS_LEN]) -> &[u8] {
    let len = if node[0] == TYPE_V4 {
        NODE_V4_LEN
    } else {
        NODE_LEN_MAX
    };
    let (head, _) = node.split_at(len);
    head
}
