use super::Tuple;
use super::wire::{self, Block, Header, SynOptions};
use crate::checksum;
use crate::ip::{self, PROTOCOL_TCP};
use crate::seq::Seq;

#[derive(Debug, Clone, Copy)]
pub enum Extra<'a> {
    None,
    Syn(SynOptions),
    Sack(&'a [Block]),
}

#[derive(Debug, Clone, Copy)]
pub struct Outgoing<'a> {
    pub seq: Seq,
    pub ack: Seq,
    pub flags: u8,
    pub window: u16,
    pub extra: Extra<'a>,
    pub payload: (&'a [u8], &'a [u8]),
}

pub fn options_bytes(extra: &Extra<'_>) -> usize {
    match extra {
        Extra::None | Extra::Sack([]) => 0,
        Extra::Syn(options) => {
            4 + if options.sack_permitted { 4 } else { 0 }
                + if options.window_shift.is_some() { 4 } else { 0 }
        }
        Extra::Sack(blocks) => 4 + 8 * blocks.len().min(wire::SACK_BLOCKS_MAX),
    }
}

pub fn write(into: &mut [u8], tuple: &Tuple, segment: &Outgoing<'_>) -> Option<usize> {
    let options = options_bytes(&segment.extra);
    let payload_bytes = segment.payload.0.len() + segment.payload.1.len();
    let tcp_bytes = wire::TCP_HEADER_BYTES + options + payload_bytes;
    let ip_bytes = ip::write_header(into, tuple.local, tuple.remote, PROTOCOL_TCP, tcp_bytes)?;
    let tcp = into.get_mut(ip_bytes..ip_bytes + tcp_bytes)?;
    let header = Header {
        source_port: tuple.local_port,
        destination_port: tuple.remote_port,
        seq: segment.seq,
        ack: segment.ack,
        flags: segment.flags,
        window: segment.window,
    };
    let header_bytes = wire::write_header(tcp, &header, options)?;
    let option_area = tcp.get_mut(wire::TCP_HEADER_BYTES..header_bytes)?;
    let written = match segment.extra {
        Extra::None | Extra::Sack([]) => 0,
        Extra::Syn(syn) => wire::write_syn_options(option_area, syn)?,
        Extra::Sack(blocks) => wire::write_sack_option(option_area, blocks)?,
    };
    if written != options {
        return None;
    }
    let (first, second) = segment.payload;
    tcp.get_mut(header_bytes..header_bytes + first.len())?
        .copy_from_slice(first);
    tcp.get_mut(header_bytes + first.len()..tcp_bytes)?
        .copy_from_slice(second);
    let pseudo = ip::pseudo_sum(tuple.local, tuple.remote, PROTOCOL_TCP, tcp_bytes);
    let [high, low] = checksum::finish(checksum::sum(tcp, pseudo)).to_be_bytes();
    *tcp.get_mut(16)? = high;
    *tcp.get_mut(17)? = low;
    Some(ip_bytes + tcp_bytes)
}

pub fn reset_for(into: &mut [u8], tuple: &Tuple, segment: &wire::Segment<'_>) -> Option<usize> {
    let outgoing = if segment.has(wire::ACK) {
        Outgoing {
            seq: segment.ack,
            ack: Seq(0),
            flags: wire::RST,
            window: 0,
            extra: Extra::None,
            payload: (&[], &[]),
        }
    } else {
        Outgoing {
            seq: Seq(0),
            ack: segment.seq.add(segment.seq_len()),
            flags: wire::RST | wire::ACK,
            window: 0,
            extra: Extra::None,
            payload: (&[], &[]),
        }
    };
    write(into, tuple, &outgoing)
}
