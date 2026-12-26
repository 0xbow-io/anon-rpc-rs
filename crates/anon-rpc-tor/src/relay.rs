use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;
use core::net::IpAddr;

use crate::crypt::Body;
use crate::rng::Drbg;
use crate::wire::{Reader, Truncated};

pub const RELAY_HEADER_LEN: usize = 11;
pub const RELAY_DATA_MAX: usize = 498;
pub const PADDING_ZEROS: usize = 4;
pub const SENDME_V1_TAG_LEN: usize = 20;
pub const V1_TAG_LEN: usize = 16;
pub const V1_HEADER_LEN: usize = V1_TAG_LEN + 3;
pub const V1_STREAM_ID_LEN: usize = 2;
pub const V1_DATA_MAX: usize = crate::cell::CELL_BODY_LEN - V1_HEADER_LEN;
pub const V1_STREAM_DATA_MAX: usize = V1_DATA_MAX - V1_STREAM_ID_LEN;

pub const LINK_SPECIFIERS_MAX: usize = 8;
const PORT_DIGITS_MAX: usize = 5;

const _: () = assert!(RELAY_HEADER_LEN + RELAY_DATA_MAX == crate::cell::CELL_BODY_LEN);
const _: () = assert!(V1_DATA_MAX == 490 && V1_STREAM_DATA_MAX == 488);
const _: () = assert!(V1_STREAM_DATA_MAX < V1_DATA_MAX && V1_DATA_MAX < RELAY_DATA_MAX);
const _: () = assert!(u16::MAX.ilog10() as usize + 1 == PORT_DIGITS_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum RelayCommand {
    Begin = 1,
    Data = 2,
    End = 3,
    Connected = 4,
    Sendme = 5,
    Extended = 7,
    Truncate = 8,
    Truncated = 9,
    Drop = 10,
    Resolve = 11,
    Resolved = 12,
    BeginDir = 13,
    Extend2 = 14,
    Extended2 = 15,
    EstablishRendezvous = 33,
    Introduce1 = 34,
    Rendezvous2 = 37,
    RendezvousEstablished = 39,
    IntroduceAck = 40,
    Xoff = 43,
    Xon = 44,
}

impl RelayCommand {
    pub fn from_u8(value: u8) -> Option<Self> {
        Some(match value {
            1 => Self::Begin,
            2 => Self::Data,
            3 => Self::End,
            4 => Self::Connected,
            5 => Self::Sendme,
            7 => Self::Extended,
            8 => Self::Truncate,
            9 => Self::Truncated,
            10 => Self::Drop,
            11 => Self::Resolve,
            12 => Self::Resolved,
            13 => Self::BeginDir,
            14 => Self::Extend2,
            15 => Self::Extended2,
            33 => Self::EstablishRendezvous,
            34 => Self::Introduce1,
            37 => Self::Rendezvous2,
            39 => Self::RendezvousEstablished,
            40 => Self::IntroduceAck,
            43 => Self::Xoff,
            44 => Self::Xon,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelayError {
    Truncated,
    LengthTooLarge,
    UnknownCommand(u8),
    EmptyData,
    UnknownSendmeVersion(u8),
    BadAddressType,
    StreamIdMismatch,
}

impl From<Truncated> for RelayError {
    fn from(_: Truncated) -> Self {
        Self::Truncated
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelayCell<'a> {
    pub command: u8,
    pub stream_id: u16,
    pub data: &'a [u8],
}

impl<'a> RelayCell<'a> {
    pub fn decode(body: &'a Body) -> Result<Self, RelayError> {
        let mut reader = Reader::new(body);
        let command = reader.u8()?;
        reader.take(2)?;
        let stream_id = reader.u16()?;
        reader.take(4)?;
        let len = reader.u16()?;
        if usize::from(len) > RELAY_DATA_MAX {
            return Err(RelayError::LengthTooLarge);
        }
        let data = reader.take(usize::from(len))?;
        Ok(Self {
            command,
            stream_id,
            data,
        })
    }

    pub fn command(&self) -> Result<RelayCommand, RelayError> {
        RelayCommand::from_u8(self.command).ok_or(RelayError::UnknownCommand(self.command))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelayFormat {
    V0,
    V1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamIdRule {
    Required,
    Absent,
}

pub fn v1_stream_id_rule(command: u8) -> Option<StreamIdRule> {
    match command {
        1..=4 | 11..=13 | 16..=18 | 43 | 44 => Some(StreamIdRule::Required),
        5..=10 | 14 | 15 | 19..=22 | 32..=40 => Some(StreamIdRule::Absent),
        _ => None,
    }
}

fn command_rule(command: RelayCommand) -> Option<StreamIdRule> {
    v1_stream_id_rule(command as u8)
}

impl RelayFormat {
    pub fn data_max(self, command: RelayCommand) -> usize {
        match (self, command_rule(command)) {
            (Self::V0, _) => RELAY_DATA_MAX,
            (Self::V1, Some(StreamIdRule::Required)) => V1_STREAM_DATA_MAX,
            (Self::V1, _) => V1_DATA_MAX,
        }
    }

    pub fn encode(
        self,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
        drbg: &mut Drbg,
    ) -> Result<Body, RelayError> {
        if data.len() > self.data_max(command) {
            return Err(RelayError::LengthTooLarge);
        }
        match self {
            Self::V0 => Ok(encode(command, stream_id, data, drbg)),
            Self::V1 => encode_v1(command, stream_id, data, drbg),
        }
    }

    pub fn decode(self, body: &Body) -> Result<RelayCell<'_>, RelayError> {
        match self {
            Self::V0 => RelayCell::decode(body),
            Self::V1 => RelayCell::decode_v1(body),
        }
    }
}

impl<'a> RelayCell<'a> {
    pub fn decode_v1(body: &'a Body) -> Result<Self, RelayError> {
        let mut reader = Reader::new(body);
        reader.take(V1_TAG_LEN)?;
        let command = reader.u8()?;
        let len = usize::from(reader.u16()?);
        let rule = v1_stream_id_rule(command).ok_or(RelayError::UnknownCommand(command))?;
        let stream_id = match rule {
            StreamIdRule::Required => reader.u16()?,
            StreamIdRule::Absent => 0,
        };
        if rule == StreamIdRule::Required && stream_id == 0 {
            return Err(RelayError::StreamIdMismatch);
        }
        let data = reader.take(len)?;
        Ok(Self {
            command,
            stream_id,
            data,
        })
    }
}

fn encode_v1(
    command: RelayCommand,
    stream_id: u16,
    data: &[u8],
    drbg: &mut Drbg,
) -> Result<Body, RelayError> {
    let rule = v1_stream_id_rule(command as u8).ok_or(RelayError::UnknownCommand(command as u8))?;
    let routed = rule == StreamIdRule::Required;
    if routed != (stream_id != 0) {
        return Err(RelayError::StreamIdMismatch);
    }
    let len = u16::try_from(data.len()).map_err(|_| RelayError::LengthTooLarge)?;
    let mut body = [0u8; crate::cell::CELL_BODY_LEN];
    let [len_high, len_low] = len.to_be_bytes();
    body[V1_TAG_LEN..V1_HEADER_LEN].copy_from_slice(&[command as u8, len_high, len_low]);
    let start = if routed {
        body[V1_HEADER_LEN..V1_HEADER_LEN + V1_STREAM_ID_LEN]
            .copy_from_slice(&stream_id.to_be_bytes());
        V1_HEADER_LEN + V1_STREAM_ID_LEN
    } else {
        V1_HEADER_LEN
    };
    let (_, rest) = body.split_at_mut(start);
    let Some(payload) = rest.get_mut(..data.len()) else {
        return Err(RelayError::LengthTooLarge);
    };
    payload.copy_from_slice(data);
    if let Some(random) = crate::handshake::tail_mut(rest, data.len() + PADDING_ZEROS) {
        drbg.fill_padding(random);
    }
    Ok(body)
}

pub fn encode(command: RelayCommand, stream_id: u16, data: &[u8], drbg: &mut Drbg) -> Body {
    assert!(data.len() <= RELAY_DATA_MAX);
    let [stream_high, stream_low] = stream_id.to_be_bytes();
    let [len_high, len_low] = u16::try_from(data.len()).unwrap_or(0).to_be_bytes();
    let header: [u8; RELAY_HEADER_LEN] = [
        command as u8,
        0,
        0,
        stream_high,
        stream_low,
        0,
        0,
        0,
        0,
        len_high,
        len_low,
    ];
    let mut body = [0u8; crate::cell::CELL_BODY_LEN];
    let (head, rest) = body.split_at_mut(RELAY_HEADER_LEN);
    head.copy_from_slice(&header);
    let (payload, padding) = rest.split_at_mut(data.len());
    payload.copy_from_slice(data);
    if let Some(random) = padding.get_mut(PADDING_ZEROS..padding.len()) {
        drbg.fill_padding(random);
    }
    body
}

fn decimal_digit(value: u16, place: u16) -> u8 {
    let [digit, _] = (value / place % 10).to_le_bytes();
    b'0' + digit
}

fn port_digits(port: u16) -> ([u8; PORT_DIGITS_MAX], usize) {
    let digits = [
        decimal_digit(port, 10_000),
        decimal_digit(port, 1_000),
        decimal_digit(port, 100),
        decimal_digit(port, 10),
        decimal_digit(port, 1),
    ];
    let start = if port >= 10_000 {
        0
    } else if port >= 1_000 {
        1
    } else if port >= 100 {
        2
    } else if port >= 10 {
        3
    } else {
        4
    };
    (digits, start)
}

const BEGIN_TAIL_LEN_MAX: usize = 1 + 5 + 1 + 4;
const BRACKETED_V6_LEN_MAX: usize = 2 + 39;

pub fn begin(host: &[u8], port: u16, flags: u32) -> Vec<u8> {
    let mut data = Vec::new();
    data.reserve_exact(host.len().min(RELAY_DATA_MAX) + BEGIN_TAIL_LEN_MAX);
    data.extend_from_slice(host);
    end_begin(data, port, flags)
}

pub fn begin_target(host: &str, port: u16, flags: u32) -> Vec<u8> {
    let data = if let Ok(IpAddr::V6(address)) = host.parse::<IpAddr>() {
        let mut text = String::with_capacity(BRACKETED_V6_LEN_MAX + BEGIN_TAIL_LEN_MAX);
        let _ = write!(text, "[{address}]");
        text.into_bytes()
    } else {
        let mut data = Vec::new();
        data.reserve_exact(host.len().min(RELAY_DATA_MAX) + BEGIN_TAIL_LEN_MAX);
        data.extend_from_slice(host.as_bytes());
        data.make_ascii_lowercase();
        data
    };
    end_begin(data, port, flags)
}

fn end_begin(mut data: Vec<u8>, port: u16, flags: u32) -> Vec<u8> {
    data.push(b':');
    let (digits, start) = port_digits(port);
    let (_, significant) = digits.split_at(start);
    data.extend_from_slice(significant);
    data.push(0);
    if flags != 0 {
        data.extend_from_slice(&flags.to_be_bytes());
    }
    data
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4([u8; 4]),
    V6([u8; 16]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Connected {
    pub address: Option<(Address, u32)>,
}

impl Connected {
    pub fn parse(data: &[u8]) -> Result<Self, RelayError> {
        if data.is_empty() {
            return Ok(Self { address: None });
        }
        let mut reader = Reader::new(data);
        let v4 = reader.array::<4>()?;
        let address = if v4 == [0; 4] {
            if reader.u8()? != 6 {
                return Err(RelayError::BadAddressType);
            }
            Address::V6(reader.array::<16>()?)
        } else {
            Address::V4(v4)
        };
        let ttl = reader.u32()?;
        Ok(Self {
            address: Some((address, ttl)),
        })
    }
}

pub const END_REASON_MISC: u8 = 1;
pub const END_REASON_RESOLVEFAILED: u8 = 2;
pub const END_REASON_CONNECTREFUSED: u8 = 3;
pub const END_REASON_EXITPOLICY: u8 = 4;
pub const END_REASON_DESTROY: u8 = 5;
pub const END_REASON_DONE: u8 = 6;
pub const END_REASON_TIMEOUT: u8 = 7;
pub const END_REASON_NOROUTE: u8 = 8;
pub const END_REASON_HIBERNATING: u8 = 9;
pub const END_REASON_INTERNAL: u8 = 10;
pub const END_REASON_RESOURCELIMIT: u8 = 11;
pub const END_REASON_CONNRESET: u8 = 12;
pub const END_REASON_TORPROTOCOL: u8 = 13;
pub const END_REASON_NOTDIRECTORY: u8 = 14;

pub fn end_reason(data: &[u8]) -> u8 {
    data.first().copied().unwrap_or(END_REASON_MISC)
}

pub fn sendme_v1(tag: &[u8; SENDME_V1_TAG_LEN]) -> Vec<u8> {
    let mut data = Vec::new();
    data.push(1);
    data.extend_from_slice(&[0, 20]);
    data.extend_from_slice(tag);
    data
}

pub fn sendme(tag: &crate::crypt::SendmeTag) -> Vec<u8> {
    match tag {
        crate::crypt::SendmeTag::Digest(digest) => sendme_v1(digest),
        crate::crypt::SendmeTag::Cgo(cgo) => {
            let len = u16::try_from(cgo.len()).unwrap_or(0);
            let mut data = Vec::new();
            data.push(1);
            data.extend_from_slice(&len.to_be_bytes());
            data.extend_from_slice(cgo);
            data
        }
    }
}

pub fn parse_sendme(data: &[u8]) -> Result<Option<&[u8]>, RelayError> {
    let mut reader = Reader::new(data);
    if reader.is_empty() {
        return Ok(None);
    }
    match reader.u8()? {
        0 => Ok(None),
        1 => {
            let len = reader.u16()?;
            Ok(Some(reader.take(usize::from(len))?))
        }
        version => Err(RelayError::UnknownSendmeVersion(version)),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkSpecifier {
    Ipv4([u8; 4], u16),
    Ipv6([u8; 16], u16),
    RsaId([u8; 20]),
    Ed25519Id([u8; 32]),
    Unrecognized(u8, Vec<u8>),
}

impl LinkSpecifier {
    fn kind(&self) -> u8 {
        match self {
            Self::Ipv4(..) => 0,
            Self::Ipv6(..) => 1,
            Self::RsaId(_) => 2,
            Self::Ed25519Id(_) => 3,
            Self::Unrecognized(kind, _) => *kind,
        }
    }

    fn write(&self, out: &mut Vec<u8>) -> Result<(), RelayError> {
        let start = out.len();
        out.extend_from_slice(&[self.kind(), 0]);
        match self {
            Self::Ipv4(address, port) => {
                out.extend_from_slice(address);
                out.extend_from_slice(&port.to_be_bytes());
            }
            Self::Ipv6(address, port) => {
                out.extend_from_slice(address);
                out.extend_from_slice(&port.to_be_bytes());
            }
            Self::RsaId(id) => out.extend_from_slice(id),
            Self::Ed25519Id(id) => out.extend_from_slice(id),
            Self::Unrecognized(_, body) => out.extend_from_slice(body),
        }
        let len = u8::try_from(out.len() - start - 2).map_err(|_| RelayError::LengthTooLarge)?;
        if let Some(slot) = out.get_mut(start + 1) {
            *slot = len;
        }
        Ok(())
    }
}

pub const HANDSHAKE_NTOR: u16 = 2;
pub const HANDSHAKE_NTOR_V3: u16 = 3;

pub fn extend2(
    specifiers: &[LinkSpecifier],
    handshake_type: u16,
    onionskin: &[u8],
) -> Result<Vec<u8>, RelayError> {
    let count = u8::try_from(specifiers.len()).map_err(|_| RelayError::LengthTooLarge)?;
    let len = u16::try_from(onionskin.len()).map_err(|_| RelayError::LengthTooLarge)?;
    let mut data = Vec::new();
    data.reserve_exact(RELAY_DATA_MAX);
    data.push(count);
    for specifier in specifiers {
        specifier.write(&mut data)?;
    }
    data.extend_from_slice(&handshake_type.to_be_bytes());
    data.extend_from_slice(&len.to_be_bytes());
    data.extend_from_slice(onionskin);
    Ok(data)
}

pub fn parse_extended2(data: &[u8]) -> Result<&[u8], RelayError> {
    let mut reader = Reader::new(data);
    let len = reader.u16()?;
    Ok(reader.take(usize::from(len))?)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer<'a> {
    Hostname(&'a [u8]),
    V4([u8; 4]),
    V6([u8; 16]),
    TransientError,
    NontransientError,
    Unknown,
}

pub fn parse_resolved(data: &[u8]) -> Result<Vec<(Answer<'_>, u32)>, RelayError> {
    let mut reader = Reader::new(data);
    let mut answers = Vec::new();
    // Bound: each answer consumes at least six bytes of `data`.
    while !reader.is_empty() {
        let kind = reader.u8()?;
        let len = reader.u8()?;
        let value = reader.take(usize::from(len))?;
        let ttl = reader.u32()?;
        let answer = match (kind, value.len()) {
            (0, _) => Answer::Hostname(value),
            (4, 4) => Answer::V4(value.try_into().map_err(|_| RelayError::BadAddressType)?),
            (6, 16) => Answer::V6(value.try_into().map_err(|_| RelayError::BadAddressType)?),
            (4 | 6, _) => return Err(RelayError::BadAddressType),
            (0xF0, _) => Answer::TransientError,
            (0xF1, _) => Answer::NontransientError,
            _ => Answer::Unknown,
        };
        answers.push((answer, ttl));
    }
    Ok(answers)
}
