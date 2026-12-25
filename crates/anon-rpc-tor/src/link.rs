use alloc::vec::Vec;

use crate::wire::{Reader, Truncated};

pub const LINK_VERSIONS: [u16; 2] = [4, 5];
const VERSION_LEN: usize = 2;
const VERSIONS_BODY_LEN: usize = LINK_VERSIONS.len() * VERSION_LEN;
const AUTH_CHALLENGE_LEN: usize = 32;
const AUTH_METHOD_LEN: usize = 2;
const NETINFO_TIME_LEN: usize = 4;
const ADDRESS_HEADER_LEN: usize = 2;
const ADDRESS_TYPE_IPV4: u8 = 4;
const ADDRESS_TYPE_IPV6: u8 = 6;
const IPV4_LEN: u8 = 4;
const IPV6_LEN: u8 = 16;
const ADDRESS_COUNT_LEN: usize = 1;

const _: () = assert!(LINK_VERSIONS[0] < LINK_VERSIONS[1]);
const _: () = assert!(VERSION_LEN == u16::BITS as usize / 8);
const _: () = assert!(NETINFO_TIME_LEN == u32::BITS as usize / 8);
const _: () = assert!(
    NETINFO_TIME_LEN + 2 * (ADDRESS_HEADER_LEN + IPV6_LEN as usize) + ADDRESS_COUNT_LEN
        <= crate::cell::CELL_BODY_LEN
);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkError {
    Truncated,
    VersionsOddLength,
    NoCommonVersion,
    MissingCert(u8),
    DuplicateCert(u8),
}

impl From<Truncated> for LinkError {
    fn from(_: Truncated) -> Self {
        Self::Truncated
    }
}

pub(crate) fn versions_body() -> [u8; VERSIONS_BODY_LEN] {
    let [lower, higher] = LINK_VERSIONS;
    let [lower_high, lower_low] = lower.to_be_bytes();
    let [higher_high, higher_low] = higher.to_be_bytes();
    [lower_high, lower_low, higher_high, higher_low]
}

pub fn negotiate(body: &[u8]) -> Result<u16, LinkError> {
    if !body.len().is_multiple_of(2) {
        return Err(LinkError::VersionsOddLength);
    }
    let mut best = None;
    for pair in body.as_chunks::<VERSION_LEN>().0 {
        let version = u16::from_be_bytes(*pair);
        if LINK_VERSIONS.contains(&version) && best.is_none_or(|best| version > best) {
            best = Some(version);
        }
    }
    best.ok_or(LinkError::NoCommonVersion)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertEntry<'a> {
    pub cert_type: u8,
    pub body: &'a [u8],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Certs<'a> {
    count: u8,
    entries: &'a [u8],
}

impl<'a> Certs<'a> {
    pub fn parse(body: &'a [u8]) -> Result<Self, LinkError> {
        let mut reader = Reader::new(body);
        let count = reader.u8()?;
        let start = body.len() - reader.remaining();
        let mut whole = true;
        for _ in 0..count {
            if read_cert(&mut reader).is_err() {
                whole = false;
                break;
            }
        }
        if !whole {
            return Err(LinkError::Truncated);
        }
        let end = body.len() - reader.remaining();
        let entries = body.get(start..end).ok_or(LinkError::Truncated)?;
        Ok(Self { count, entries })
    }

    pub fn iter(&self) -> impl Iterator<Item = CertEntry<'a>> + use<'a> {
        CertIter {
            reader: Reader::new(self.entries),
            left: self.count,
        }
    }

    pub fn get(&self, cert_type: u8) -> Option<&'a [u8]> {
        let mut reader = Reader::new(self.entries);
        let mut left = self.count;
        next_of_type(&mut reader, &mut left, cert_type)
    }

    pub fn only(&self, cert_type: u8) -> Result<&'a [u8], LinkError> {
        let mut reader = Reader::new(self.entries);
        let mut left = self.count;
        let body = next_of_type(&mut reader, &mut left, cert_type)
            .ok_or(LinkError::MissingCert(cert_type))?;
        if next_of_type(&mut reader, &mut left, cert_type).is_some() {
            return Err(LinkError::DuplicateCert(cert_type));
        }
        Ok(body)
    }
}

fn next_of_type<'a>(reader: &mut Reader<'a>, left: &mut u8, cert_type: u8) -> Option<&'a [u8]> {
    // Bound: `left` counts down from the CERTS cell's one-byte count; each turn takes one.
    while *left > 0 {
        *left -= 1;
        let entry = read_cert(reader).ok()?;
        if entry.cert_type == cert_type {
            return Some(entry.body);
        }
    }
    None
}

struct CertIter<'a> {
    reader: Reader<'a>,
    left: u8,
}

impl<'a> Iterator for CertIter<'a> {
    type Item = CertEntry<'a>;

    fn next(&mut self) -> Option<CertEntry<'a>> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        read_cert(&mut self.reader).ok()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(usize::from(self.left)))
    }
}

fn read_cert<'a>(reader: &mut Reader<'a>) -> Result<CertEntry<'a>, Truncated> {
    let cert_type = reader.u8()?;
    let len = reader.u16()?;
    let body = reader.take(usize::from(len))?;
    Ok(CertEntry { cert_type, body })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthChallenge {
    pub challenge: [u8; AUTH_CHALLENGE_LEN],
    pub methods: u16,
}

impl AuthChallenge {
    pub fn parse(body: &[u8]) -> Result<Self, LinkError> {
        let mut reader = Reader::new(body);
        let challenge = reader.array::<AUTH_CHALLENGE_LEN>()?;
        let methods = reader.u16()?;
        reader.take(usize::from(methods) * AUTH_METHOD_LEN)?;
        Ok(Self { challenge, methods })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NetAddress {
    V4([u8; IPV4_LEN as usize]),
    V6([u8; IPV6_LEN as usize]),
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Netinfo {
    pub time_s: u32,
    pub other: NetAddress,
}

impl Netinfo {
    pub fn parse(body: &[u8]) -> Result<Self, LinkError> {
        let mut reader = Reader::new(body);
        let time_s = reader.u32()?;
        let other = read_address(&mut reader)?;
        let count = reader.u8()?;
        for _ in 0..count {
            read_address(&mut reader)?;
        }
        Ok(Self { time_s, other })
    }

    pub(crate) fn client_body(relay: NetAddress) -> Vec<u8> {
        let mut body = Vec::new();
        body.extend_from_slice(&0u32.to_be_bytes());
        write_address(relay, &mut body);
        body.push(0);
        assert!(body.len() >= NETINFO_TIME_LEN + ADDRESS_HEADER_LEN + ADDRESS_COUNT_LEN);
        assert!(body.len() <= crate::cell::CELL_BODY_LEN);
        body
    }
}

fn read_address(reader: &mut Reader<'_>) -> Result<NetAddress, LinkError> {
    let kind = reader.u8()?;
    let len = reader.u8()?;
    let value = reader.take(usize::from(len))?;
    Ok(match (kind, len) {
        (ADDRESS_TYPE_IPV4, IPV4_LEN) => {
            NetAddress::V4(value.try_into().map_err(|_| LinkError::Truncated)?)
        }
        (ADDRESS_TYPE_IPV6, IPV6_LEN) => {
            NetAddress::V6(value.try_into().map_err(|_| LinkError::Truncated)?)
        }
        _ => NetAddress::Other,
    })
}

fn write_address(address: NetAddress, out: &mut Vec<u8>) {
    match address {
        NetAddress::V4(octets) => {
            out.extend_from_slice(&[ADDRESS_TYPE_IPV4, IPV4_LEN]);
            out.extend_from_slice(&octets);
        }
        NetAddress::V6(octets) => {
            out.extend_from_slice(&[ADDRESS_TYPE_IPV6, IPV6_LEN]);
            out.extend_from_slice(&octets);
        }
        NetAddress::Other => out.extend_from_slice(&[0, 0]),
    }
}
