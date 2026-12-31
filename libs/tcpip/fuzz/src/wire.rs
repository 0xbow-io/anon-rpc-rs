use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

use smoltcp::phy::ChecksumCapabilities;
use smoltcp::wire::{
    IpAddress, IpProtocol, Ipv4Packet, Ipv4Repr, Ipv6Packet, Ipv6Repr, TcpPacket, TcpRepr,
};
use tcpip::tcp::wire as ours;
use tcpip::{Addresses, Config, Stack, StreamId, StreamState};

use crate::{CLIENT_V4, SERVER_PORT, SERVER_V4};

pub const CLIENT_V6: Ipv6Addr = Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 2);
pub const SERVER_V6: Ipv6Addr = Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 7);
pub const MTU: u16 = 1280;
pub const PAYLOAD_BYTES_MAX: usize = 1400;
pub const OUTPUTS_MAX: usize = 256;
const NANOS: u64 = 1_000_000;

#[derive(Debug, Clone, Copy)]
pub struct Header<'a> {
    pub source: IpAddr,
    pub destination: IpAddr,
    pub source_port: u16,
    pub destination_port: u16,
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    pub options: &'a [u8],
}

fn smol(address: IpAddr) -> IpAddress {
    match address {
        IpAddr::V4(v4) => IpAddress::Ipv4(v4),
        IpAddr::V6(v6) => IpAddress::Ipv6(v6),
    }
}

pub fn build(header: &Header<'_>, payload: &[u8], good_checksum: bool) -> Vec<u8> {
    let options = header
        .options
        .get(..header.options.len().min(40) / 4 * 4)
        .unwrap_or(&[]);
    let tcp_bytes = 20 + options.len() + payload.len();
    let mut tcp = vec![0u8; tcp_bytes];
    tcp[0..2].copy_from_slice(&header.source_port.to_be_bytes());
    tcp[2..4].copy_from_slice(&header.destination_port.to_be_bytes());
    tcp[4..8].copy_from_slice(&header.seq.to_be_bytes());
    tcp[8..12].copy_from_slice(&header.ack.to_be_bytes());
    tcp[12] = u8::try_from((20 + options.len()) / 4).unwrap_or(5) << 4;
    tcp[13] = header.flags;
    tcp[14..16].copy_from_slice(&header.window.to_be_bytes());
    tcp[20..20 + options.len()].copy_from_slice(options);
    tcp[20 + options.len()..].copy_from_slice(payload);
    let mut packet = TcpPacket::new_unchecked(&mut tcp);
    packet.fill_checksum(&smol(header.source), &smol(header.destination));
    if !good_checksum {
        tcp[16] ^= 0x5a;
    }
    let length = u16::try_from(tcp_bytes).unwrap_or(u16::MAX);
    match (header.source, header.destination) {
        (IpAddr::V4(source), IpAddr::V4(destination)) => {
            let repr = Ipv4Repr {
                src_addr: source,
                dst_addr: destination,
                next_header: IpProtocol::Tcp,
                payload_len: usize::from(length),
                hop_limit: 64,
            };
            let mut out = vec![0u8; 20 + tcp_bytes];
            repr.emit(
                &mut Ipv4Packet::new_unchecked(&mut out[..]),
                &ChecksumCapabilities::default(),
            );
            out[20..].copy_from_slice(&tcp);
            out
        }
        (IpAddr::V6(source), IpAddr::V6(destination)) => {
            let repr = Ipv6Repr {
                src_addr: source,
                dst_addr: destination,
                next_header: IpProtocol::Tcp,
                payload_len: usize::from(length),
                hop_limit: 64,
            };
            let mut out = vec![0u8; 40 + tcp_bytes];
            repr.emit(&mut Ipv6Packet::new_unchecked(&mut out[..]));
            out[40..].copy_from_slice(&tcp);
            out
        }
        _ => Vec::new(),
    }
}

pub fn word_sum(bytes: &[u8], initial: u32) -> u16 {
    let mut total = initial;
    for pair in bytes.chunks(2) {
        let high = u32::from(pair[0]) << 8;
        let low = pair.get(1).map_or(0, |byte| u32::from(*byte));
        total += high | low;
        total = (total & 0xffff) + (total >> 16);
    }
    u16::try_from((total & 0xffff) + (total >> 16)).unwrap_or(0xffff)
}

fn pseudo(source: IpAddr, destination: IpAddr, protocol: u8, length: usize) -> u32 {
    let mut bytes = Vec::new();
    match (source, destination) {
        (IpAddr::V4(source), IpAddr::V4(destination)) => {
            bytes.extend_from_slice(&source.octets());
            bytes.extend_from_slice(&destination.octets());
        }
        (IpAddr::V6(source), IpAddr::V6(destination)) => {
            bytes.extend_from_slice(&source.octets());
            bytes.extend_from_slice(&destination.octets());
        }
        _ => {}
    }
    bytes.extend_from_slice(&u32::try_from(length).unwrap_or(u32::MAX).to_be_bytes());
    bytes.extend_from_slice(&[0, 0, 0, protocol]);
    u32::from(word_sum(&bytes, 0))
}

pub fn transport_verifies(ip: &Smol<'_>) -> bool {
    word_sum(
        ip.payload,
        pseudo(ip.source, ip.destination, ip.protocol, ip.payload.len()),
    ) == 0xffff
}

pub struct Smol<'a> {
    pub source: IpAddr,
    pub destination: IpAddr,
    pub protocol: u8,
    pub payload: &'a [u8],
}

pub fn smol_ip(packet: &[u8]) -> Option<Smol<'_>> {
    let caps = ChecksumCapabilities::ignored();
    match packet.first()? >> 4 {
        4 => {
            let parsed = Ipv4Packet::new_checked(packet).ok()?;
            let repr = Ipv4Repr::parse(&parsed, &caps).ok()?;
            let header = usize::from(parsed.header_len());
            if word_sum(packet.get(..header)?, 0) != 0xffff {
                return None;
            }
            Some(Smol {
                source: IpAddr::V4(repr.src_addr),
                destination: IpAddr::V4(repr.dst_addr),
                protocol: u8::from(repr.next_header),
                payload: packet.get(header..header + repr.payload_len)?,
            })
        }
        6 => {
            let parsed = Ipv6Packet::new_checked(packet).ok()?;
            let repr = Ipv6Repr::parse(&parsed).ok()?;
            Some(Smol {
                source: IpAddr::V6(repr.src_addr),
                destination: IpAddr::V6(repr.dst_addr),
                protocol: u8::from(repr.next_header),
                payload: packet.get(40..40 + repr.payload_len)?,
            })
        }
        _ => None,
    }
}

pub fn smol_tcp<'a>(ip: &Smol<'a>) -> Option<TcpRepr<'a>> {
    if !transport_verifies(ip) {
        return None;
    }
    let packet = TcpPacket::new_checked(ip.payload).ok()?;
    TcpRepr::parse(
        &packet,
        &smol(ip.source),
        &smol(ip.destination),
        &ChecksumCapabilities::ignored(),
    )
    .ok()
}

pub fn check_output(packet: &[u8], mtu: u16) -> Result<(), String> {
    if packet.len() > usize::from(mtu) {
        return Err(format!(
            "a {} byte packet exceeds the {mtu} byte MTU",
            packet.len()
        ));
    }
    let ip = smol_ip(packet).ok_or("smoltcp refuses the IP header we sent")?;
    let parsed = tcpip::ip::parse(packet, true)
        .map_err(|refused| format!("we refuse our own IP header: {refused:?}"))?;
    if parsed.source != ip.source
        || parsed.destination != ip.destination
        || parsed.protocol != ip.protocol
    {
        return Err("the two parsers read our IP header differently".into());
    }
    if ip.protocol != 6 {
        return Ok(());
    }
    let repr = smol_tcp(&ip).ok_or("smoltcp refuses the TCP segment we sent")?;
    let segment = ours::parse(parsed.payload)
        .map_err(|refused| format!("we refuse our own segment: {refused:?}"))?;
    if repr.seq_number.0.cast_unsigned() != segment.seq.0
        || repr.payload.len() != segment.payload.len()
    {
        return Err("the two parsers read our segment differently".into());
    }
    Ok(())
}

pub fn compare(packet: &[u8]) -> Result<&'static str, String> {
    let theirs = smol_ip(packet);
    let mine = tcpip::ip::parse(packet, true);
    let (theirs, mine) = match (theirs, mine) {
        (None, Err(_)) => return Ok("both refuse the IP header"),
        (Some(_), Err(tcpip::Refused::ExtensionHeader)) => {
            return Ok("we refuse an IPv6 extension header");
        }
        (Some(_), Err(refused)) => {
            return Err(format!(
                "smoltcp accepts an IP header we refuse: {refused:?}"
            ));
        }
        (None, Ok(_)) => return Err("we accept an IP header smoltcp refuses".into()),
        (Some(theirs), Ok(mine)) => (theirs, mine),
    };
    if theirs.source != mine.source
        || theirs.destination != mine.destination
        || theirs.protocol != mine.protocol
        || theirs.payload != mine.payload
    {
        return Err("the parsers read the IP header differently".into());
    }
    if mine.protocol != 6 {
        return Ok("both accept a non-TCP packet");
    }
    let verified = tcpip::checksum::verifies(tcpip::checksum::sum(mine.payload, mine.pseudo_sum()));
    let segment = if verified {
        ours::parse(mine.payload).ok()
    } else {
        None
    };
    let repr = smol_tcp(&theirs);
    match (repr, segment) {
        (None, None) => Ok("both refuse the segment"),
        (Some(_), None) => Err("smoltcp accepts a segment we refuse".into()),
        (None, Some(segment)) => Ok(explain_refusal(&segment)),
        (Some(repr), Some(segment)) => same_segment(&repr, &segment),
    }
}

fn explain_refusal(segment: &ours::Segment<'_>) -> &'static str {
    let controls = [ours::SYN, ours::FIN, ours::RST]
        .iter()
        .filter(|flag| segment.has(**flag))
        .count();
    if segment.source_port == 0 || segment.destination_port == 0 {
        return "smoltcp refuses port zero; our lookup finds no stream";
    }
    if controls > 1 {
        return "smoltcp refuses two control flags; our state machine judges them";
    }
    "smoltcp refuses an option it cannot parse; we skip unknown options"
}

fn same_segment(repr: &TcpRepr<'_>, segment: &ours::Segment<'_>) -> Result<&'static str, String> {
    let ack = segment.has(ours::ACK).then_some(segment.ack.0);
    let peer_ack = repr.ack_number.map(|number| number.0.cast_unsigned());
    let sack_ours: Vec<(u32, u32)> = segment
        .options
        .sack_blocks()
        .iter()
        .map(|block| (block.start.0, block.end.0))
        .collect();
    let sack_theirs: Vec<(u32, u32)> = repr.sack_ranges.iter().flatten().copied().collect();
    let same = repr.src_port == segment.source_port
        && repr.dst_port == segment.destination_port
        && repr.seq_number.0.cast_unsigned() == segment.seq.0
        && peer_ack == ack
        && repr.window_len == segment.window
        && repr.payload == segment.payload
        && repr.max_seg_size == segment.options.mss
        && repr.window_scale == segment.options.window_shift
        && repr.sack_permitted == segment.options.sack_permitted
        && (sack_theirs == sack_ours || sack_theirs.len() < sack_ours.len());
    if same {
        Ok("both accept and agree")
    } else {
        Err(format!(
            "the parsers disagree: {repr:?} against {segment:?}"
        ))
    }
}

pub fn content(offset: u64) -> u8 {
    offset.wrapping_mul(0x9e37_79b9).to_le_bytes()[0] ^ (offset >> 11).to_le_bytes()[0]
}

pub struct Session {
    pub stack: Stack,
    pub id: StreamId,
    pub v6: bool,
    pub local_port: u16,
    pub client_next: u32,
    pub server_base: u32,
    pub delivered: u64,
    pub now_ms: u64,
    buffer: Vec<u8>,
}

impl Session {
    pub fn local(&self) -> IpAddr {
        if self.v6 {
            IpAddr::V6(CLIENT_V6)
        } else {
            IpAddr::V4(Ipv4Addr::from(CLIENT_V4))
        }
    }

    pub fn remote(&self) -> IpAddr {
        if self.v6 {
            IpAddr::V6(SERVER_V6)
        } else {
            IpAddr::V4(Ipv4Addr::from(SERVER_V4))
        }
    }

    pub fn open(v6: bool, server_base: u32) -> Result<Session, String> {
        let addresses = Addresses {
            ipv4: Ipv4Addr::from(CLIENT_V4),
            ipv6: CLIENT_V6,
            mtu: MTU,
        };
        let mut stack = Stack::new(Config::new(), addresses, &[7; 32], 0)
            .map_err(|error| format!("{error:?}"))?;
        let remote = if v6 {
            IpAddr::V6(SERVER_V6)
        } else {
            IpAddr::V4(Ipv4Addr::from(SERVER_V4))
        };
        let id = stack
            .connect(SocketAddr::new(remote, SERVER_PORT), 0)
            .map_err(|error| format!("{error:?}"))?;
        let mut session = Session {
            stack,
            id,
            v6,
            local_port: 0,
            client_next: 0,
            server_base,
            delivered: 0,
            now_ms: 0,
            buffer: vec![0; 2048],
        };
        session.drain()?;
        let options = [2, 4, 0x04, 0xd8, 1, 3, 3, 7, 4, 2, 1, 1];
        let syn_ack = Header {
            source: remote,
            destination: session.local(),
            source_port: SERVER_PORT,
            destination_port: session.local_port,
            seq: server_base.wrapping_sub(1),
            ack: session.client_next,
            flags: ours::SYN | ours::ACK,
            window: 65535,
            options: &options,
        };
        session.deliver(&build(&syn_ack, &[], true))?;
        if session.stack.stream_state(id) != Ok(StreamState::Open) {
            return Err("the handshake did not open the stream".into());
        }
        Ok(session)
    }

    pub fn deliver(&mut self, packet: &[u8]) -> Result<(), String> {
        let _ = self.stack.receive(packet, self.now_ms * NANOS);
        self.drain()
    }

    pub fn drain(&mut self) -> Result<(), String> {
        // Bound: `OUTPUTS_MAX` packets per call; more means the stack does not push back.
        for _ in 0..OUTPUTS_MAX {
            let Some(length) = self
                .stack
                .poll_transmit(&mut self.buffer, self.now_ms * NANOS)
            else {
                return self.read();
            };
            let packet = self
                .buffer
                .get(..length)
                .ok_or("poll_transmit overstated its length")?;
            check_output(packet, MTU)?;
            let parsed =
                tcpip::ip::parse(packet, true).map_err(|refused| format!("{refused:?}"))?;
            if parsed.protocol == 6 {
                let segment =
                    ours::parse(parsed.payload).map_err(|refused| format!("{refused:?}"))?;
                self.local_port = segment.source_port;
                let end = segment.seq.0.wrapping_add(segment.seq_len());
                if end.wrapping_sub(self.client_next).cast_signed() > 0 || self.client_next == 0 {
                    self.client_next = end;
                }
            }
        }
        Err(format!(
            "poll_transmit gave more than {OUTPUTS_MAX} packets in one go"
        ))
    }

    fn read(&mut self) -> Result<(), String> {
        // Bound: each pass consumes what `recv` lends, at most the receive window.
        loop {
            let data = self.stack.recv(self.id).unwrap_or(&[]);
            if data.is_empty() {
                return Ok(());
            }
            for (index, byte) in data.iter().enumerate() {
                let offset = self.delivered + index as u64;
                if *byte != content(offset) {
                    return Err(format!(
                        "byte {offset} delivered as {byte:#04x}, sent as {:#04x}",
                        content(offset)
                    ));
                }
            }
            let count = data.len();
            self.delivered += count as u64;
            let _ = self.stack.consume(self.id, count);
        }
    }

    pub fn advance(&mut self, ms: u64) -> Result<(), String> {
        self.now_ms += ms;
        self.drain()
    }
}

pub fn repair(packet: &[u8]) -> Vec<u8> {
    let mut fixed = packet.to_vec();
    let (header, length) = match fixed.first().map(|byte| byte >> 4) {
        Some(4) if fixed.len() >= 20 => {
            let header = usize::from(fixed[0] & 0x0f) * 4;
            let total = usize::from(u16::from_be_bytes([fixed[2], fixed[3]]));
            if header < 20 || total < header || fixed.len() < total {
                return fixed;
            }
            fixed[10] = 0;
            fixed[11] = 0;
            let sum = !word_sum(&fixed[..header], 0);
            fixed[10..12].copy_from_slice(&sum.to_be_bytes());
            (header, total - header)
        }
        Some(6) if fixed.len() >= 40 => {
            let length = usize::from(u16::from_be_bytes([fixed[4], fixed[5]]));
            if fixed.len() < 40 + length {
                return fixed;
            }
            (40, length)
        }
        _ => return fixed,
    };
    let Some(ip) = smol_ip(&fixed) else {
        return fixed;
    };
    if ip.protocol != 6 || length < 20 {
        return fixed;
    }
    let initial = pseudo(ip.source, ip.destination, ip.protocol, length);
    fixed[header + 16] = 0;
    fixed[header + 17] = 0;
    let sum = !word_sum(&fixed[header..header + length], initial);
    fixed[header + 16..header + 18].copy_from_slice(&sum.to_be_bytes());
    fixed
}
