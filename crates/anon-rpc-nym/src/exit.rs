use core::net::{Ipv4Addr, Ipv6Addr};

use crate::wire::{Short, Writer};

pub const HEADER_LEN: usize = 16;
const KIND_STREAM: [u8; 2] = 3u16.to_le_bytes();
pub const PACKET_LEN_MAX: usize = 1500;
const VERSION_DATA: u8 = 9;
const PROVIDER_IP_ROUTER: u8 = 1;
const VARINT_U16: u8 = 251;
const VARINT_U32: u8 = 252;
const VARINT_U64: u8 = 253;
const VARINT_MAX: usize = 9;
pub const DATA_OVERHEAD: usize = HEADER_LEN + 3 + 3 + 2;
pub const CONNECT_LEN_MAX: usize = HEADER_LEN + 4 + VARINT_MAX + 1 + TIMESTAMP_LEN_MAX;
const TIMESTAMP_LEN_MAX: usize = 3 + 3 + 3 + 5 + 3;
pub const MTU_MIN: u16 = 1280;
pub const MTU_FALLBACK: u16 = 1420;
const SECONDS_PER_DAY: u64 = 86_400;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Version {
    V9,
    V10,
}

impl Version {
    fn byte(self) -> u8 {
        match self {
            Self::V9 => 9,
            Self::V10 => 10,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameKind {
    Open,
    Data,
}

pub fn put_header(writer: &mut Writer<'_>, stream: u64, kind: FrameKind, sequence: u32) {
    writer.put(&KIND_STREAM);
    writer.put(&stream.to_be_bytes());
    writer.put(&[match kind {
        FrameKind::Open => 0,
        FrameKind::Data => 1,
    }]);
    writer.put(&sequence.to_be_bytes());
    writer.put(&[0]);
}

fn put_varint(writer: &mut Writer<'_>, value: u64) {
    if let Ok(byte) = u8::try_from(value)
        && byte < VARINT_U16
    {
        writer.put(&[byte]);
    } else if let Ok(short) = u16::try_from(value) {
        writer.put(&[VARINT_U16]);
        writer.put(&short.to_be_bytes());
    } else if let Ok(word) = u32::try_from(value) {
        writer.put(&[VARINT_U32]);
        writer.put(&word.to_be_bytes());
    } else {
        writer.put(&[VARINT_U64]);
        writer.put(&value.to_be_bytes());
    }
}

fn varint_len(value: usize) -> usize {
    match value {
        0..=250 => 1,
        251..=0xffff => 3,
        _ => 5,
    }
}

pub fn data_len(packet_len: usize) -> usize {
    HEADER_LEN + 3 + varint_len(packet_len + 2) + 2 + packet_len
}

pub fn put_data(writer: &mut Writer<'_>, stream: u64, sequence: u32, packet: &[u8]) {
    assert!(packet.len() <= PACKET_LEN_MAX);
    put_header(writer, stream, FrameKind::Data, sequence);
    writer.put(&[VERSION_DATA, PROVIDER_IP_ROUTER, 0]);
    let len = u16::try_from(packet.len()).unwrap_or(0);
    put_varint(writer, u64::from(len) + 2);
    writer.put(&len.to_be_bytes());
    writer.put(packet);
}

pub struct Connect {
    pub stream: u64,
    pub request: u64,
    pub version: Version,
    pub unix_seconds: u64,
    pub nanos: u32,
}

pub fn put_connect(writer: &mut Writer<'_>, connect: &Connect) {
    put_header(writer, connect.stream, FrameKind::Data, 0);
    writer.put(&[connect.version.byte(), PROVIDER_IP_ROUTER, 1, 0]);
    put_varint(writer, connect.request);
    writer.put(&[0]);
    put_timestamp(writer, connect.unix_seconds, connect.nanos);
}

pub fn connect_len(connect: &Connect) -> usize {
    let mut out = [0u8; CONNECT_LEN_MAX];
    let mut writer = Writer::new(&mut out);
    put_connect(&mut writer, connect);
    CONNECT_LEN_MAX - writer.left()
}

fn put_timestamp(writer: &mut Writer<'_>, unix_seconds: u64, nanos: u32) {
    let (year, ordinal) = year_and_ordinal(unix_seconds / SECONDS_PER_DAY);
    let second = unix_seconds % SECONDS_PER_DAY;
    put_varint(writer, u64::from(year) << 1);
    put_varint(writer, u64::from(ordinal));
    for part in [second / 3600, second / 60 % 60, second % 60] {
        writer.put(&[u8::try_from(part).unwrap_or(0)]);
    }
    put_varint(writer, u64::from(nanos));
    writer.put(&[0; 3]);
}

const DAYS_400Y: u64 = 146_097;
const DAYS_100Y: u64 = 36_524;
const DAYS_4Y: u64 = 1461;
const DAYS_1601_TO_1970: u64 = 134_774;

fn year_and_ordinal(days: u64) -> (u32, u16) {
    let since = days.saturating_add(DAYS_1601_TO_1970);
    let (cycles, rest) = (since / DAYS_400Y, since % DAYS_400Y);
    let centuries = (rest / DAYS_100Y).min(3);
    let rest = rest - centuries * DAYS_100Y;
    let (fours, rest) = (rest / DAYS_4Y, rest % DAYS_4Y);
    let years = (rest / 365).min(3);
    let ordinal = rest - years * 365 + 1;
    let year = 1601 + cycles * 400 + centuries * 100 + fours * 4 + years;
    (
        u32::try_from(year).unwrap_or(u32::MAX >> 1),
        u16::try_from(ordinal).unwrap_or(1),
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Addresses {
    pub v4: Ipv4Addr,
    pub v6: Ipv6Addr,
    pub mtu: u16,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Incoming<'a> {
    Packets(&'a [u8]),
    Connected { request: u64, addresses: Addresses },
    Refused { request: u64 },
    Disconnected,
    PolicyRefused(&'a str),
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BadExit {
    Malformed,
    Stranger,
    Version(u8),
}

impl From<Short> for BadExit {
    fn from(_: Short) -> Self {
        Self::Malformed
    }
}

struct Decoder<'a>(crate::wire::Reader<'a>);

impl<'a> Decoder<'a> {
    fn varint(&mut self) -> Result<u64, BadExit> {
        let value = match self.0.u8()? {
            byte @ 0..VARINT_U16 => u64::from(byte),
            VARINT_U16 => u64::from(self.0.u16()?),
            VARINT_U32 => u64::from(self.0.u32()?),
            VARINT_U64 => self.0.u64()?,
            _ => return Err(BadExit::Malformed),
        };
        Ok(value)
    }

    fn bytes(&mut self) -> Result<&'a [u8], BadExit> {
        let len = usize::try_from(self.varint()?).map_err(|_| BadExit::Malformed)?;
        Ok(self.0.take(len)?)
    }

    fn end(self) -> Result<(), BadExit> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(BadExit::Malformed)
        }
    }
}

pub fn parse(message: &[u8], stream: u64) -> Result<Incoming<'_>, BadExit> {
    let mut reader = crate::wire::Reader::new(message);
    if reader.array::<2>()? != KIND_STREAM {
        return Err(BadExit::Stranger);
    }
    if reader.u64()? != stream || reader.u8()? != 1 {
        return Err(BadExit::Stranger);
    }
    reader.take(5)?;
    let version = match reader.u8()? {
        9 => Version::V9,
        10 => Version::V10,
        other => return Err(BadExit::Version(other)),
    };
    let mut decoder = Decoder(reader);
    match decoder.varint()? {
        0 => {
            let packets = decoder.bytes()?;
            decoder.end()?;
            Ok(Incoming::Packets(packets))
        }
        1 => control(decoder, version),
        _ => Err(BadExit::Malformed),
    }
}

fn control(mut decoder: Decoder<'_>, version: Version) -> Result<Incoming<'_>, BadExit> {
    match decoder.varint()? {
        0 => connected(decoder, version),
        1 | 2 => Ok(Incoming::Disconnected),
        3 | 4 => Ok(Incoming::Other),
        5 => info(decoder),
        _ => Err(BadExit::Malformed),
    }
}

fn connected(mut decoder: Decoder<'_>, version: Version) -> Result<Incoming<'_>, BadExit> {
    let request = decoder.varint()?;
    match decoder.varint()? {
        0 => {
            let v4 = Ipv4Addr::from(decoder.0.array::<4>()?);
            let v6 = Ipv6Addr::from(decoder.0.array::<16>()?);
            let mtu = match version {
                Version::V9 => MTU_FALLBACK,
                Version::V10 => u16::try_from(decoder.varint()?).map_err(|_| BadExit::Malformed)?,
            };
            decoder.end()?;
            let mtu = mtu.clamp(MTU_MIN, 1500);
            Ok(Incoming::Connected {
                request,
                addresses: Addresses { v4, v6, mtu },
            })
        }
        1 => Ok(Incoming::Refused { request }),
        _ => Err(BadExit::Malformed),
    }
}

fn info(mut decoder: Decoder<'_>) -> Result<Incoming<'_>, BadExit> {
    decoder.varint()?;
    match decoder.varint()? {
        2 => {
            let target = core::str::from_utf8(decoder.bytes()?);
            target
                .map(Incoming::PolicyRefused)
                .map_err(|_| BadExit::Malformed)
        }
        0 | 1 => Ok(Incoming::Other),
        _ => Err(BadExit::Malformed),
    }
}

pub struct Packets<'a>(&'a [u8]);

pub fn packets(bundle: &[u8]) -> Packets<'_> {
    Packets(bundle)
}

impl<'a> Iterator for Packets<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<&'a [u8]> {
        let (len, rest) = self.0.split_first_chunk::<2>()?;
        let len = usize::from(u16::from_be_bytes(*len));
        let (packet, rest) = rest.split_at_checked(len)?;
        self.0 = rest;
        Some(packet)
    }
}
