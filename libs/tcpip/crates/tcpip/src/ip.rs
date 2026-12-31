use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use crate::checksum;

pub const IPV4_HEADER_BYTES: usize = 20;
pub const IPV6_HEADER_BYTES: usize = 40;
pub const PROTOCOL_ICMP: u8 = 1;
pub const PROTOCOL_TCP: u8 = 6;
pub const PROTOCOL_UDP: u8 = 17;
pub const PROTOCOL_ICMPV6: u8 = 58;
pub const HOP_LIMIT: u8 = 64;
const IPV6_EXTENSION_HEADERS: [u8; 11] = [0, 43, 44, 50, 51, 60, 135, 139, 140, 253, 254];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refused {
    Truncated,
    Version,
    HeaderChecksum,
    Fragment,
    ExtensionHeader,
    Protocol,
    NotForUs,
    Checksum,
    Malformed,
    NoListener,
    OutOfWindow,
    AckUnacceptable,
    Challenged,
    TimeWait,
    Unmatched,
    QueueFull,
}

#[derive(Debug, Clone, Copy)]
pub struct Packet<'a> {
    pub source: IpAddr,
    pub destination: IpAddr,
    pub protocol: u8,
    pub header: &'a [u8],
    pub payload: &'a [u8],
}

impl Packet<'_> {
    pub fn pseudo_sum(&self) -> u64 {
        pseudo_sum(
            self.source,
            self.destination,
            self.protocol,
            self.payload.len(),
        )
    }
}

pub fn pseudo_sum(source: IpAddr, destination: IpAddr, protocol: u8, length: usize) -> u64 {
    let tail = u64::from(protocol) + length as u64;
    match (source, destination) {
        (IpAddr::V4(source), IpAddr::V4(destination)) => {
            checksum::sum(&destination.octets(), checksum::sum(&source.octets(), tail))
        }
        (IpAddr::V6(source), IpAddr::V6(destination)) => {
            checksum::sum(&destination.octets(), checksum::sum(&source.octets(), tail))
        }
        (IpAddr::V4(source), IpAddr::V6(destination)) => {
            checksum::sum(&destination.octets(), checksum::sum(&source.octets(), tail))
        }
        (IpAddr::V6(source), IpAddr::V4(destination)) => {
            checksum::sum(&destination.octets(), checksum::sum(&source.octets(), tail))
        }
    }
}

fn octets4(bytes: &[u8]) -> Option<[u8; 4]> {
    bytes.get(..4)?.try_into().ok()
}

fn octets16(bytes: &[u8]) -> Option<[u8; 16]> {
    bytes.get(..16)?.try_into().ok()
}

pub fn parse(packet: &[u8], verify: bool) -> Result<Packet<'_>, Refused> {
    match packet.first().map(|byte| byte >> 4) {
        Some(4) => parse_v4(packet, verify),
        Some(6) => parse_v6(packet),
        Some(_) => Err(Refused::Version),
        None => Err(Refused::Truncated),
    }
}

fn parse_v4(packet: &[u8], verify: bool) -> Result<Packet<'_>, Refused> {
    let first = *packet.first().ok_or(Refused::Truncated)?;
    let header_bytes = usize::from(first & 0x0f) * 4;
    if header_bytes < IPV4_HEADER_BYTES {
        return Err(Refused::Malformed);
    }
    let header = packet.get(..header_bytes).ok_or(Refused::Truncated)?;
    let total = usize::from(u16::from_be_bytes([
        *header.get(2).ok_or(Refused::Truncated)?,
        *header.get(3).ok_or(Refused::Truncated)?,
    ]));
    if total < header_bytes {
        return Err(Refused::Malformed);
    }
    let whole = packet.get(..total).ok_or(Refused::Truncated)?;
    if verify
        && !checksum::verifies(checksum::sum(header, 0))
        && !sim_canary!("ipv4-checksum-ignored")
    {
        return Err(Refused::HeaderChecksum);
    }
    let flags = u16::from_be_bytes([
        *header.get(6).ok_or(Refused::Truncated)?,
        *header.get(7).ok_or(Refused::Truncated)?,
    ]);
    if flags & 0x3fff != 0 && !sim_canary!("ipv4-fragment-accepted") {
        return Err(Refused::Fragment);
    }
    let source = Ipv4Addr::from(
        octets4(header.get(12..).ok_or(Refused::Truncated)?).ok_or(Refused::Truncated)?,
    );
    let destination = Ipv4Addr::from(
        octets4(header.get(16..).ok_or(Refused::Truncated)?).ok_or(Refused::Truncated)?,
    );
    Ok(Packet {
        source: IpAddr::V4(source),
        destination: IpAddr::V4(destination),
        protocol: *header.get(9).ok_or(Refused::Truncated)?,
        header,
        payload: whole.get(header_bytes..).ok_or(Refused::Truncated)?,
    })
}

fn parse_v6(packet: &[u8]) -> Result<Packet<'_>, Refused> {
    let header = packet.get(..IPV6_HEADER_BYTES).ok_or(Refused::Truncated)?;
    let length = usize::from(u16::from_be_bytes([
        *header.get(4).ok_or(Refused::Truncated)?,
        *header.get(5).ok_or(Refused::Truncated)?,
    ]));
    let payload = packet
        .get(IPV6_HEADER_BYTES..IPV6_HEADER_BYTES + length)
        .ok_or(Refused::Truncated)?;
    let next = *header.get(6).ok_or(Refused::Truncated)?;
    if IPV6_EXTENSION_HEADERS.contains(&next) {
        if !sim_canary!("ipv6-extension-skipped") {
            return Err(Refused::ExtensionHeader);
        }
        return skip_extension(header, payload);
    }
    Ok(Packet {
        source: IpAddr::V6(Ipv6Addr::from(
            octets16(header.get(8..).ok_or(Refused::Truncated)?).ok_or(Refused::Truncated)?,
        )),
        destination: IpAddr::V6(Ipv6Addr::from(
            octets16(header.get(24..).ok_or(Refused::Truncated)?).ok_or(Refused::Truncated)?,
        )),
        protocol: next,
        header,
        payload,
    })
}

fn skip_extension<'a>(header: &'a [u8], payload: &'a [u8]) -> Result<Packet<'a>, Refused> {
    let next = *payload.first().ok_or(Refused::Truncated)?;
    let skip = (usize::from(*payload.get(1).ok_or(Refused::Truncated)?) + 1) * 8;
    Ok(Packet {
        source: IpAddr::V6(Ipv6Addr::from(
            octets16(header.get(8..).ok_or(Refused::Truncated)?).ok_or(Refused::Truncated)?,
        )),
        destination: IpAddr::V6(Ipv6Addr::from(
            octets16(header.get(24..).ok_or(Refused::Truncated)?).ok_or(Refused::Truncated)?,
        )),
        protocol: next,
        header,
        payload: payload.get(skip..).ok_or(Refused::Truncated)?,
    })
}

pub fn header_bytes(address: IpAddr) -> usize {
    match address {
        IpAddr::V4(_) => IPV4_HEADER_BYTES,
        IpAddr::V6(_) => IPV6_HEADER_BYTES,
    }
}

pub fn write_header(
    into: &mut [u8],
    source: IpAddr,
    destination: IpAddr,
    protocol: u8,
    payload_bytes: usize,
) -> Option<usize> {
    match (source, destination) {
        (IpAddr::V4(source), IpAddr::V4(destination)) => {
            write_v4(into, source, destination, protocol, payload_bytes)
        }
        (IpAddr::V6(source), IpAddr::V6(destination)) => {
            write_v6(into, source, destination, protocol, payload_bytes)
        }
        _ => None,
    }
}

fn write_v4(
    into: &mut [u8],
    source: Ipv4Addr,
    destination: Ipv4Addr,
    protocol: u8,
    payload_bytes: usize,
) -> Option<usize> {
    let total = u16::try_from(IPV4_HEADER_BYTES + payload_bytes).ok()?;
    let header = into.get_mut(..IPV4_HEADER_BYTES)?;
    let [total_high, total_low] = total.to_be_bytes();
    header.get_mut(..12)?.copy_from_slice(&[
        0x45, 0, total_high, total_low, 0, 0, 0x40, 0, HOP_LIMIT, protocol, 0, 0,
    ]);
    header.get_mut(12..16)?.copy_from_slice(&source.octets());
    header
        .get_mut(16..20)?
        .copy_from_slice(&destination.octets());
    let [high, low] = checksum::checksum(header).to_be_bytes();
    *header.get_mut(10)? = high;
    *header.get_mut(11)? = low;
    Some(IPV4_HEADER_BYTES)
}

fn write_v6(
    into: &mut [u8],
    source: Ipv6Addr,
    destination: Ipv6Addr,
    protocol: u8,
    payload_bytes: usize,
) -> Option<usize> {
    let length = u16::try_from(payload_bytes).ok()?;
    let header = into.get_mut(..IPV6_HEADER_BYTES)?;
    let [length_high, length_low] = length.to_be_bytes();
    header.get_mut(..8)?.copy_from_slice(&[
        0x60,
        0,
        0,
        0,
        length_high,
        length_low,
        protocol,
        HOP_LIMIT,
    ]);
    header.get_mut(8..24)?.copy_from_slice(&source.octets());
    header
        .get_mut(24..40)?
        .copy_from_slice(&destination.octets());
    Some(IPV6_HEADER_BYTES)
}
