use core::net::IpAddr;

use crate::checksum;
use crate::ip::{self, PROTOCOL_ICMP, PROTOCOL_ICMPV6, Packet, Refused};

pub const ECHO_HEADER_BYTES: usize = 8;
pub const ECHO_PAYLOAD_BYTES: usize = 8;
pub const QUOTE_BYTES_MIN: usize = 8;
pub const IPV4_MTU_MIN: u16 = 576;
pub const IPV6_MTU_MIN: u16 = 1280;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unreachable {
    Network,
    Host,
    Protocol,
    Port,
    Prohibited,
    Other(u8),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    Unreachable(Unreachable),
    TooBig(u16),
    TimeExceeded,
}

#[derive(Debug, Clone, Copy)]
pub enum Message<'a> {
    EchoReply {
        id: u16,
        seq: u16,
        payload: &'a [u8],
    },
    Error {
        kind: ErrorKind,
        quoted: Packet<'a>,
        transport: &'a [u8],
    },
    Ignored,
}

pub fn parse<'a>(packet: &Packet<'a>) -> Result<Message<'a>, Refused> {
    let body = packet.payload;
    if body.len() < 8 {
        return Err(Refused::Truncated);
    }
    let v6 = packet.protocol == PROTOCOL_ICMPV6;
    let initial = if v6 { packet.pseudo_sum() } else { 0 };
    if !checksum::verifies(checksum::sum(body, initial)) && !sim_canary!("icmp-checksum-ignored") {
        return Err(Refused::Checksum);
    }
    let kind = *body.first().ok_or(Refused::Truncated)?;
    let code = *body.get(1).ok_or(Refused::Truncated)?;
    let word = |at: usize| -> Result<u16, Refused> {
        Ok(u16::from_be_bytes([
            *body.get(at).ok_or(Refused::Truncated)?,
            *body.get(at + 1).ok_or(Refused::Truncated)?,
        ]))
    };
    let error = match (v6, kind) {
        (false, 0) | (true, 129) => {
            return Ok(Message::EchoReply {
                id: word(4)?,
                seq: word(6)?,
                payload: body.get(8..).ok_or(Refused::Truncated)?,
            });
        }
        (false, 3) if code == 4 => ErrorKind::TooBig(word(6)?),
        (false, 3) => ErrorKind::Unreachable(unreachable_v4(code)),
        (false, 11) | (true, 3) => ErrorKind::TimeExceeded,
        (true, 1) => ErrorKind::Unreachable(unreachable_v6(code)),
        (true, 2) => ErrorKind::TooBig(
            u16::try_from(u32::from(word(4)?) << 16 | u32::from(word(6)?)).unwrap_or(u16::MAX),
        ),
        _ => return Ok(Message::Ignored),
    };
    let quoted_bytes = body.get(8..).ok_or(Refused::Truncated)?;
    let quoted = parse_quoted(quoted_bytes)?;
    if quoted.payload.len() < QUOTE_BYTES_MIN {
        return Err(Refused::Truncated);
    }
    Ok(Message::Error {
        kind: error,
        quoted,
        transport: quoted.payload,
    })
}

fn parse_quoted(bytes: &[u8]) -> Result<Packet<'_>, Refused> {
    let version = bytes
        .first()
        .map(|byte| byte >> 4)
        .ok_or(Refused::Truncated)?;
    let header_bytes = match version {
        4 => usize::from(bytes.first().map_or(0, |byte| byte & 0x0f)) * 4,
        6 => ip::IPV6_HEADER_BYTES,
        _ => return Err(Refused::Version),
    };
    if header_bytes < ip::IPV4_HEADER_BYTES {
        return Err(Refused::Malformed);
    }
    let header = bytes.get(..header_bytes).ok_or(Refused::Truncated)?;
    let payload = bytes.get(header_bytes..).ok_or(Refused::Truncated)?;
    let address = |at: usize, wide: bool| -> Result<IpAddr, Refused> {
        if wide {
            let octets: [u8; 16] = header
                .get(at..at + 16)
                .ok_or(Refused::Truncated)?
                .try_into()
                .map_err(|_| Refused::Truncated)?;
            Ok(IpAddr::from(octets))
        } else {
            let octets: [u8; 4] = header
                .get(at..at + 4)
                .ok_or(Refused::Truncated)?
                .try_into()
                .map_err(|_| Refused::Truncated)?;
            Ok(IpAddr::from(octets))
        }
    };
    let (source, destination, protocol) = if version == 4 {
        (
            address(12, false)?,
            address(16, false)?,
            *header.get(9).ok_or(Refused::Truncated)?,
        )
    } else {
        (
            address(8, true)?,
            address(24, true)?,
            *header.get(6).ok_or(Refused::Truncated)?,
        )
    };
    Ok(Packet {
        source,
        destination,
        protocol,
        header,
        payload,
    })
}

fn unreachable_v4(code: u8) -> Unreachable {
    match code {
        0 | 6 | 11 => Unreachable::Network,
        1 | 7 | 12 => Unreachable::Host,
        2 => Unreachable::Protocol,
        3 => Unreachable::Port,
        9 | 10 | 13 => Unreachable::Prohibited,
        other => Unreachable::Other(other),
    }
}

fn unreachable_v6(code: u8) -> Unreachable {
    match code {
        0 => Unreachable::Network,
        1 | 5 | 6 => Unreachable::Prohibited,
        3 => Unreachable::Host,
        4 => Unreachable::Port,
        other => Unreachable::Other(other),
    }
}

pub fn write_echo(
    into: &mut [u8],
    source: IpAddr,
    destination: IpAddr,
    id: u16,
    seq: u16,
    payload: &[u8; ECHO_PAYLOAD_BYTES],
) -> Option<usize> {
    let protocol = if destination.is_ipv4() {
        PROTOCOL_ICMP
    } else {
        PROTOCOL_ICMPV6
    };
    let message_bytes = ECHO_HEADER_BYTES + ECHO_PAYLOAD_BYTES;
    let header_bytes = ip::write_header(into, source, destination, protocol, message_bytes)?;
    let message = into.get_mut(header_bytes..header_bytes + message_bytes)?;
    let kind = if destination.is_ipv4() { 8 } else { 128 };
    let [id_high, id_low] = id.to_be_bytes();
    let [seq_high, seq_low] = seq.to_be_bytes();
    message
        .get_mut(..ECHO_HEADER_BYTES)?
        .copy_from_slice(&[kind, 0, 0, 0, id_high, id_low, seq_high, seq_low]);
    message
        .get_mut(ECHO_HEADER_BYTES..)?
        .copy_from_slice(payload);
    let initial = if destination.is_ipv4() {
        0
    } else {
        ip::pseudo_sum(source, destination, protocol, message_bytes)
    };
    let [high, low] = checksum::finish(checksum::sum(message, initial)).to_be_bytes();
    *message.get_mut(2)? = high;
    *message.get_mut(3)? = low;
    Some(header_bytes + message_bytes)
}
