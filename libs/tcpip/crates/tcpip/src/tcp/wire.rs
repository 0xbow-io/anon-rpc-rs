use crate::ip::{self, Refused};
use crate::seq::Seq;

pub const TCP_HEADER_BYTES: usize = 20;
pub const OPTIONS_BYTES_MAX: usize = 40;
pub const SACK_BLOCKS_MAX: usize = 4;
pub const WINDOW_SHIFT_MAX: u8 = 14;

pub const FIN: u8 = 0x01;
pub const SYN: u8 = 0x02;
pub const RST: u8 = 0x04;
pub const PSH: u8 = 0x08;
pub const ACK: u8 = 0x10;

const OPTION_END: u8 = 0;
const OPTION_NOP: u8 = 1;
const OPTION_MSS: u8 = 2;
const OPTION_WINDOW_SCALE: u8 = 3;
const OPTION_SACK_PERMITTED: u8 = 4;
const OPTION_SACK: u8 = 5;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Block {
    pub start: Seq,
    pub end: Seq,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct Options {
    pub mss: Option<u16>,
    pub window_shift: Option<u8>,
    pub sack_permitted: bool,
    pub sack: [Block; SACK_BLOCKS_MAX],
    pub sack_count: usize,
}

impl Options {
    pub fn sack_blocks(&self) -> &[Block] {
        self.sack.get(..self.sack_count).unwrap_or(&[])
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Segment<'a> {
    pub source_port: u16,
    pub destination_port: u16,
    pub seq: Seq,
    pub ack: Seq,
    pub flags: u8,
    pub window: u16,
    pub options: Options,
    pub payload: &'a [u8],
}

impl Segment<'_> {
    pub fn has(&self, flag: u8) -> bool {
        self.flags & flag != 0
    }

    pub fn seq_len(&self) -> u32 {
        let mut length = u32::try_from(self.payload.len()).unwrap_or(u32::MAX);
        if self.has(SYN) {
            length += 1;
        }
        if self.has(FIN) {
            length += 1;
        }
        length
    }
}

pub fn is_bare_ack(packet: &[u8]) -> bool {
    let Ok(ip) = ip::parse(packet, false) else {
        return false;
    };
    let (Some(offset), Some(flags)) = (ip.payload.get(12), ip.payload.get(13)) else {
        return false;
    };
    ip.protocol == ip::PROTOCOL_TCP
        && flags & (ACK | FIN | SYN | RST) == ACK
        && usize::from(offset >> 4) * 4 == ip.payload.len()
}

fn be16(bytes: &[u8], at: usize) -> Result<u16, Refused> {
    Ok(u16::from_be_bytes([
        *bytes.get(at).ok_or(Refused::Truncated)?,
        *bytes.get(at + 1).ok_or(Refused::Truncated)?,
    ]))
}

fn be32(bytes: &[u8], at: usize) -> Result<u32, Refused> {
    Ok(u32::from(be16(bytes, at)?) << 16 | u32::from(be16(bytes, at + 2)?))
}

pub fn parse(bytes: &[u8]) -> Result<Segment<'_>, Refused> {
    let offset_byte = *bytes.get(12).ok_or(Refused::Truncated)?;
    let header_bytes = usize::from(offset_byte >> 4) * 4;
    if header_bytes < TCP_HEADER_BYTES {
        return Err(Refused::Malformed);
    }
    let options_bytes = bytes
        .get(TCP_HEADER_BYTES..header_bytes)
        .ok_or(Refused::Truncated)?;
    Ok(Segment {
        source_port: be16(bytes, 0)?,
        destination_port: be16(bytes, 2)?,
        seq: Seq(be32(bytes, 4)?),
        ack: Seq(be32(bytes, 8)?),
        flags: *bytes.get(13).ok_or(Refused::Truncated)? & 0x3f,
        window: be16(bytes, 14)?,
        options: parse_options(options_bytes)?,
        payload: bytes.get(header_bytes..).ok_or(Refused::Truncated)?,
    })
}

fn parse_options(bytes: &[u8]) -> Result<Options, Refused> {
    let mut options = Options::default();
    let mut at = 0;
    // Bound: `at` grows by at least one each pass, up to `OPTIONS_BYTES_MAX`.
    while at < bytes.len() {
        let kind = *bytes.get(at).ok_or(Refused::Truncated)?;
        if kind == OPTION_END {
            break;
        }
        if kind == OPTION_NOP {
            at += 1;
            continue;
        }
        let length = usize::from(*bytes.get(at + 1).ok_or(Refused::Malformed)?);
        if length < 2 {
            return Err(Refused::Malformed);
        }
        let body = bytes.get(at + 2..at + length).ok_or(Refused::Malformed)?;
        read_option(&mut options, kind, body)?;
        at += length;
    }
    Ok(options)
}

fn read_option(options: &mut Options, kind: u8, body: &[u8]) -> Result<(), Refused> {
    match kind {
        OPTION_MSS => {
            let value = be16(body, 0)?;
            if body.len() != 2 {
                return Err(Refused::Malformed);
            }
            options.mss = Some(value);
        }
        OPTION_WINDOW_SCALE => {
            if body.len() != 1 {
                return Err(Refused::Malformed);
            }
            let shift = *body.first().ok_or(Refused::Malformed)?;
            options.window_shift = Some(shift.min(WINDOW_SHIFT_MAX));
        }
        OPTION_SACK_PERMITTED => {
            if !body.is_empty() {
                return Err(Refused::Malformed);
            }
            options.sack_permitted = true;
        }
        OPTION_SACK => {
            if body.is_empty() || !body.len().is_multiple_of(8) {
                return Err(Refused::Malformed);
            }
            let count = (body.len() / 8).min(SACK_BLOCKS_MAX);
            for index in 0..count {
                let block = Block {
                    start: Seq(be32(body, index * 8)?),
                    end: Seq(be32(body, index * 8 + 4)?),
                };
                if let Some(slot) = options.sack.get_mut(index) {
                    *slot = block;
                }
            }
            options.sack_count = count;
        }
        _ => {}
    }
    Ok(())
}

#[derive(Debug, Clone, Copy)]
pub struct Header {
    pub source_port: u16,
    pub destination_port: u16,
    pub seq: Seq,
    pub ack: Seq,
    pub flags: u8,
    pub window: u16,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct SynOptions {
    pub mss: u16,
    pub window_shift: Option<u8>,
    pub sack_permitted: bool,
}

pub fn write_syn_options(into: &mut [u8], options: SynOptions) -> Option<usize> {
    let [mss_high, mss_low] = options.mss.to_be_bytes();
    let mut length = 4;
    into.get_mut(..4)?
        .copy_from_slice(&[OPTION_MSS, 4, mss_high, mss_low]);
    if options.sack_permitted {
        into.get_mut(length..length + 4)?.copy_from_slice(&[
            OPTION_NOP,
            OPTION_NOP,
            OPTION_SACK_PERMITTED,
            2,
        ]);
        length += 4;
    }
    if let Some(shift) = options.window_shift {
        into.get_mut(length..length + 4)?.copy_from_slice(&[
            OPTION_NOP,
            OPTION_WINDOW_SCALE,
            3,
            shift,
        ]);
        length += 4;
    }
    Some(length)
}

pub fn write_sack_option(into: &mut [u8], blocks: &[Block]) -> Option<usize> {
    if blocks.is_empty() {
        return Some(0);
    }
    let count = blocks.len().min(SACK_BLOCKS_MAX);
    let length = 2 + count * 8;
    into.get_mut(..4)?.copy_from_slice(&[
        OPTION_NOP,
        OPTION_NOP,
        OPTION_SACK,
        u8::try_from(length).ok()?,
    ]);
    for (index, block) in blocks.iter().take(count).enumerate() {
        let at = 4 + index * 8;
        into.get_mut(at..at + 4)?
            .copy_from_slice(&block.start.0.to_be_bytes());
        into.get_mut(at + 4..at + 8)?
            .copy_from_slice(&block.end.0.to_be_bytes());
    }
    Some(2 + length)
}

pub fn write_header(into: &mut [u8], header: &Header, options_bytes: usize) -> Option<usize> {
    let header_bytes = TCP_HEADER_BYTES + options_bytes;
    let offset = u8::try_from(header_bytes / 4).ok()? << 4;
    let fixed = into.get_mut(..TCP_HEADER_BYTES)?;
    let [sp_high, sp_low] = header.source_port.to_be_bytes();
    let [dp_high, dp_low] = header.destination_port.to_be_bytes();
    let [s0, s1, s2, s3] = header.seq.0.to_be_bytes();
    let [a0, a1, a2, a3] = header.ack.0.to_be_bytes();
    let [w_high, w_low] = header.window.to_be_bytes();
    fixed.copy_from_slice(&[
        sp_high,
        sp_low,
        dp_high,
        dp_low,
        s0,
        s1,
        s2,
        s3,
        a0,
        a1,
        a2,
        a3,
        offset,
        header.flags,
        w_high,
        w_low,
        0,
        0,
        0,
        0,
    ]);
    Some(header_bytes)
}
