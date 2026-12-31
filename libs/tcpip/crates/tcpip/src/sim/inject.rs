use core::net::IpAddr;
use std::string::String;
use std::vec::Vec;

use super::check::Key;
use crate::checksum;
use crate::ip::{self, PROTOCOL_ICMP, PROTOCOL_ICMPV6, PROTOCOL_TCP, PROTOCOL_UDP};
use crate::seq::Seq;
use crate::tcp::Tuple;
use crate::tcp::emit::{self, Extra, Outgoing};
use crate::tcp::wire::{self, ACK, FIN, RST, SYN};

pub const QUOTE_BYTES_MAX: usize = 1232;

pub fn tcp_summary(packet: &[u8]) -> Option<(Key, Seq, bool)> {
    let parsed = ip::parse(packet, false).ok()?;
    if parsed.protocol != PROTOCOL_TCP {
        return None;
    }
    let segment = wire::parse(parsed.payload).ok()?;
    let pure = segment.payload.is_empty() && segment.flags & (SYN | FIN | RST) == 0;
    Some((
        Key {
            local_port: segment.source_port,
            remote_port: segment.destination_port,
        },
        segment.ack,
        pure,
    ))
}

pub fn reset_key(packet: &[u8]) -> Option<(Key, Seq)> {
    let parsed = ip::parse(packet, false).ok()?;
    if parsed.protocol != PROTOCOL_TCP {
        return None;
    }
    let segment = wire::parse(parsed.payload).ok()?;
    (segment.flags & RST != 0).then_some((
        Key {
            local_port: segment.destination_port,
            remote_port: segment.source_port,
        },
        segment.seq,
    ))
}

pub fn is_echo_reply(packet: &[u8]) -> bool {
    let Ok(parsed) = ip::parse(packet, false) else {
        return false;
    };
    let kind = parsed.payload.first().copied();
    (parsed.protocol == PROTOCOL_ICMP && kind == Some(0))
        || (parsed.protocol == PROTOCOL_ICMPV6 && kind == Some(129))
}

pub fn corrupt(packet: &[u8], bit: u64) -> Option<Vec<u8>> {
    let v6 = packet.first().is_some_and(|byte| byte >> 4 == 6);
    let covered: Vec<usize> = (0..packet.len())
        .filter(|&at| !v6 || (at >= 4 && at != 7))
        .collect();
    let at = *covered.get((bit as usize / 8) % covered.len().max(1))?;
    let mut corrupted = packet.to_vec();
    *corrupted.get_mut(at)? ^= 1 << (bit % 8);
    let parsed = ip::parse(packet, false).ok()?;
    if !v6 && parsed.protocol == PROTOCOL_UDP {
        let offset = ip::IPV4_HEADER_BYTES + 6;
        if corrupted.get(offset..offset + 2) == Some(&[0, 0]) {
            return None;
        }
    }
    Some(corrupted)
}

pub fn corrupt_message(packet: &[u8], bit: u64) -> Option<Vec<u8>> {
    let header = if packet.first().is_some_and(|byte| byte >> 4 == 6) {
        ip::IPV6_HEADER_BYTES
    } else {
        ip::IPV4_HEADER_BYTES
    };
    let span = packet.len().checked_sub(header)?;
    let at = header + (bit as usize / 8) % span.max(1);
    let mut corrupted = packet.to_vec();
    *corrupted.get_mut(at)? ^= 1 << (bit % 8);
    Some(corrupted)
}

pub fn too_big(router: IpAddr, client: IpAddr, mtu: u16, packet: &[u8]) -> Vec<u8> {
    let quote = packet
        .get(..packet.len().min(QUOTE_BYTES_MAX - 48))
        .unwrap_or(&[]);
    let (kind, code, word) = if router.is_ipv4() {
        (3u8, 4u8, u32::from(mtu))
    } else {
        (2u8, 0u8, u32::from(mtu))
    };
    icmp_error(router, client, kind, code, word, quote)
}

pub fn icmp_error(
    source: IpAddr,
    destination: IpAddr,
    kind: u8,
    code: u8,
    word: u32,
    quote: &[u8],
) -> Vec<u8> {
    let protocol = if source.is_ipv4() {
        PROTOCOL_ICMP
    } else {
        PROTOCOL_ICMPV6
    };
    let message_bytes = 8 + quote.len();
    let mut packet = std::vec![0u8; ip::header_bytes(source) + message_bytes];
    let header =
        ip::write_header(&mut packet, source, destination, protocol, message_bytes).unwrap_or(0);
    let Some(message) = packet.get_mut(header..) else {
        return packet;
    };
    let [w0, w1, w2, w3] = word.to_be_bytes();
    if let Some(head) = message.get_mut(..8) {
        head.copy_from_slice(&[kind, code, 0, 0, w0, w1, w2, w3]);
    }
    if let Some(body) = message.get_mut(8..) {
        body.copy_from_slice(quote);
    }
    let initial = if source.is_ipv4() {
        0
    } else {
        ip::pseudo_sum(source, destination, protocol, message_bytes)
    };
    let [high, low] = checksum::finish(checksum::sum(message, initial)).to_be_bytes();
    if let Some(sum) = message.get_mut(2..4) {
        sum.copy_from_slice(&[high, low]);
    }
    packet
}

#[derive(Debug, Clone, Copy)]
pub struct Target {
    pub peer: IpAddr,
    pub client: IpAddr,
    pub router: IpAddr,
    pub key: Key,
    pub rcv_nxt: Seq,
    pub client_snd_max: Seq,
}

fn segment(target: &Target, seq: Seq, ack: Seq, flags: u8, payload: &[u8]) -> Vec<u8> {
    let tuple = Tuple {
        local: target.peer,
        local_port: target.key.remote_port,
        remote: target.client,
        remote_port: target.key.local_port,
    };
    let mut packet = std::vec![0u8; 2048];
    let outgoing = Outgoing {
        seq,
        ack,
        flags,
        window: 1024,
        extra: Extra::None,
        payload: (payload, &[]),
    };
    let length = emit::write(&mut packet, &tuple, &outgoing).unwrap_or(0);
    packet.truncate(length);
    packet
}

pub fn forge(target: &Target, kind: u64, random: u64) -> Option<Vec<u8>> {
    let noise: Vec<u8> = (0..64)
        .map(|index| super::world::mix(random ^ index) as u8)
        .collect();
    let offset = 1 + (random % 4000) as u32;
    let good_ack = target.client_snd_max;
    match kind % 7 {
        0 => Some(segment(
            target,
            target.rcv_nxt.add(offset),
            Seq(0),
            RST,
            &[],
        )),
        1 => Some(segment(
            target,
            target.rcv_nxt.add(offset),
            good_ack,
            SYN | ACK,
            &[],
        )),
        2 => Some(segment(
            target,
            target.rcv_nxt,
            good_ack.add(0x4000_0000),
            ACK,
            &noise,
        )),
        3 => Some(forge_icmp(target, random)),
        4 => Some(forge_echo(target, random)),
        5 if target.peer.is_ipv4() => Some(fragment(segment(
            target,
            target.rcv_nxt,
            good_ack,
            ACK,
            &noise,
        ))),
        6 if target.peer.is_ipv6() => Some(hop_by_hop(&segment(
            target,
            target.rcv_nxt,
            good_ack,
            ACK,
            &noise,
        ))),
        _ => None,
    }
}

fn forge_icmp(target: &Target, random: u64) -> Vec<u8> {
    let tuple = Tuple {
        local: target.client,
        local_port: target.key.local_port,
        remote: target.peer,
        remote_port: target.key.remote_port,
    };
    let mut quoted = std::vec![0u8; 128];
    let wrong = target
        .client_snd_max
        .add(0x4000_0000 + (random % 1000) as u32);
    let outgoing = Outgoing {
        seq: wrong,
        ack: Seq(0),
        flags: ACK,
        window: 0,
        extra: Extra::None,
        payload: (&[], &[]),
    };
    let length = emit::write(&mut quoted, &tuple, &outgoing).unwrap_or(0);
    let quote = quoted.get(..length).unwrap_or(&[]);
    let too_big = random.is_multiple_of(2);
    let (kind, code, word) = match (target.router.is_ipv4(), too_big) {
        (true, true) => (3, 4, 576),
        (true, false) => (3, 1, 0),
        (false, true) => (2, 0, 1280),
        (false, false) => (1, 3, 0),
    };
    icmp_error(target.router, target.client, kind, code, word, quote)
}

fn forge_echo(target: &Target, random: u64) -> Vec<u8> {
    let mut packet = std::vec![0u8; 256];
    let token = random.to_be_bytes();
    let length = super::peer::write_echo_reply(
        &mut packet,
        target.peer,
        target.client,
        (random >> 16) as u16,
        (random >> 32) as u16,
        &token,
    )
    .unwrap_or(0);
    packet.truncate(length);
    packet
}

fn fragment(mut packet: Vec<u8>) -> Vec<u8> {
    if let Some(flags) = packet.get_mut(6) {
        *flags |= 0x20;
    }
    if let Some(sum) = packet.get_mut(10..12) {
        sum.copy_from_slice(&[0, 0]);
    }
    let sum = checksum::checksum(packet.get(..ip::IPV4_HEADER_BYTES).unwrap_or(&[]));
    if let Some(field) = packet.get_mut(10..12) {
        field.copy_from_slice(&sum.to_be_bytes());
    }
    packet
}

fn hop_by_hop(packet: &[u8]) -> Vec<u8> {
    let header = ip::IPV6_HEADER_BYTES;
    let mut out = packet.get(..header).unwrap_or(&[]).to_vec();
    let length = packet.len() - header + 8;
    if let Some(field) = out.get_mut(4..6) {
        field.copy_from_slice(&(length as u16).to_be_bytes());
    }
    if let Some(next) = out.get_mut(6) {
        *next = 0;
    }
    out.extend_from_slice(&[PROTOCOL_TCP, 0, 1, 4, 0, 0, 0, 0]);
    out.extend_from_slice(packet.get(header..).unwrap_or(&[]));
    out
}

pub fn describe(packet: &[u8]) -> String {
    let Ok(parsed) = ip::parse(packet, false) else {
        return String::from("unparsed");
    };
    if parsed.protocol != PROTOCOL_TCP {
        return std::format!("proto {} len {}", parsed.protocol, packet.len());
    }
    let Ok(segment) = wire::parse(parsed.payload) else {
        return String::from("bad tcp");
    };
    std::format!(
        "{}->{} seq {} ack {} flags {:02x} win {} len {} sack {:?}",
        segment.source_port,
        segment.destination_port,
        segment.seq.0,
        segment.ack.0,
        segment.flags,
        segment.window,
        segment.payload.len(),
        segment
            .options
            .sack_blocks()
            .iter()
            .map(|block| (block.start.0, block.end.0))
            .collect::<Vec<_>>()
    )
}
