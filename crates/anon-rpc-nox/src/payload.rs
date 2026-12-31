use alloc::string::String;
use alloc::vec::Vec;

use crate::bincode::{DecodeError, Reader, Writer};
use crate::surb::Surb;

pub const TUNNEL_ID_LEN: usize = 16;
pub const PART_DATA_MAX: usize = 30_656;
pub const REJECT_DETAIL_MAX: usize = 256;
pub const RELAYER_FRAGMENT: u32 = 3;
pub const RELAYER_ANONYMOUS_REQUEST: u32 = 4;
pub const RELAYER_SERVICE_RESPONSE: u32 = 5;
pub const RELAYER_VARIANTS: u32 = 7;
pub const SERVICE_TUNNEL_V1: u32 = 8;
pub const SERVICE_VARIANTS: u32 = 9;
pub const RELAYER_PADDED_MAX: usize = 64 * 1024;
pub const REASSEMBLED_MAX: usize = 200 * 32 * 1024;
pub const FORWARD_FRAGMENT_OVERHEAD: usize = 32;
pub const FRAGMENTS_MAX: u32 = 9_500;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Fin {
    Eof,
    NeedSurbs,
    Expired,
}

impl Fin {
    pub const ALL: [Fin; 3] = [Fin::Eof, Fin::NeedSurbs, Fin::Expired];
}

macro_rules! reject_codes {
    ($($name:ident),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum RejectCode {
            $($name),+
        }

        impl RejectCode {
            pub const ALL: &'static [RejectCode] = &[$(RejectCode::$name),+];

            pub fn name(self) -> &'static str {
                match self {
                    $(RejectCode::$name => stringify!($name)),+
                }
            }
        }
    };
}

reject_codes!(
    Malformed,
    Disabled,
    PortNotAllowed,
    HostNotAllowed,
    NotTls,
    DestinationBlocked,
    DnsFailed,
    ConnectFailed,
    SessionLimit,
    RateLimited,
    UnknownSession,
    OutOfOrder,
    ByteLimit,
    UpstreamClosed,
    Expired,
);

impl RejectCode {
    pub fn retryable(self) -> bool {
        matches!(
            self,
            RejectCode::DnsFailed
                | RejectCode::ConnectFailed
                | RejectCode::SessionLimit
                | RejectCode::RateLimited
        )
    }

    fn of_index(index: u32) -> Option<RejectCode> {
        RejectCode::ALL.get(usize::try_from(index).ok()?).copied()
    }

    fn index(self) -> u32 {
        let at = RejectCode::ALL.iter().position(|code| *code == self);
        at.and_then(|at| u32::try_from(at).ok()).unwrap_or(0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TunnelRequest<'a> {
    pub tunnel_id: [u8; TUNNEL_ID_LEN],
    pub seq: u32,
    pub open: Option<(&'a str, u16)>,
    pub ack_offset: u64,
    pub data: &'a [u8],
    pub close: bool,
    pub hold_ms: u32,
}

impl TunnelRequest<'_> {
    pub fn encoded_len(&self) -> usize {
        let open = self.open.map_or(0, |(host, _)| 8 + host.len() + 2);
        1 + 4 + TUNNEL_ID_LEN + 4 + 1 + open + 8 + 8 + self.data.len() + 1 + 4
    }

    pub fn encode(&self, out: &mut Vec<u8>) {
        let mut writer = Writer::versioned(out);
        writer
            .u32(SERVICE_TUNNEL_V1)
            .raw_bytes(&self.tunnel_id)
            .u32(self.seq);
        match self.open {
            Some((host, port)) => {
                writer.u8(1).bytes(host.as_bytes()).u16(port);
            }
            None => {
                writer.u8(0);
            }
        }
        writer
            .u64(self.ack_offset)
            .bytes(self.data)
            .bool(self.close)
            .u32(self.hold_ms);
    }
}

pub const fn anonymous_request_len(inner_len: usize, surbs_len: usize) -> usize {
    1 + 4 + 8 + inner_len + 8 + surbs_len
}

pub fn encode_anonymous_request(inner: &[u8], surbs: &[Surb], out: &mut Vec<u8>) {
    let mut writer = Writer::versioned(out);
    writer
        .u32(RELAYER_ANONYMOUS_REQUEST)
        .bytes(inner)
        .len(surbs.len());
    for surb in surbs {
        surb.encode(writer.out());
    }
}

pub fn encode_forward_fragment(
    message_id: u64,
    total: u32,
    sequence: u32,
    data: &[u8],
    out: &mut Vec<u8>,
) {
    let mut writer = Writer::versioned(out);
    writer
        .u32(RELAYER_FRAGMENT)
        .u64(message_id)
        .u32(total)
        .u32(sequence)
        .bytes(data)
        .u8(0);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fec {
    pub data_shards: u32,
    pub original_len: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fragment<'a> {
    pub message_id: u64,
    pub total: u32,
    pub sequence: u32,
    pub data: &'a [u8],
    pub fec: Option<Fec>,
}

fn read_fragment<'a>(reader: &mut Reader<'a>) -> Result<Fragment<'a>, DecodeError> {
    let message_id = reader.u64()?;
    let total = reader.u32()?;
    let sequence = reader.u32()?;
    let data = reader.bytes()?;
    let fec = if reader.option()? {
        Some(Fec {
            data_shards: reader.u32()?,
            original_len: reader.u64()?,
        })
    } else {
        None
    };
    Ok(Fragment {
        message_id,
        total,
        sequence,
        data,
        fec,
    })
}

pub fn decode_service_response(bytes: &[u8]) -> Result<(u64, Fragment<'_>), DecodeError> {
    let mut reader = Reader::versioned(bytes)?;
    if reader.variant(RELAYER_VARIANTS)? != RELAYER_SERVICE_RESPONSE {
        return Err(DecodeError::Tag);
    }
    let request_id = reader.u64()?;
    let fragment = read_fragment(&mut reader)?;
    reader.finish()?;
    Ok((request_id, fragment))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TunnelReply<'a> {
    Data {
        seq: u32,
        offset: u64,
        data: &'a [u8],
        fin: Option<Fin>,
    },
    Rejected {
        seq: u32,
        code: RejectCode,
        retryable: bool,
        detail: String,
    },
}

impl TunnelReply<'_> {
    pub fn seq(&self) -> u32 {
        match self {
            TunnelReply::Data { seq, .. } | TunnelReply::Rejected { seq, .. } => *seq,
        }
    }
}

pub fn decode_tunnel_reply(bytes: &[u8]) -> Result<TunnelReply<'_>, DecodeError> {
    let mut reader = Reader::versioned(bytes)?;
    let reply = if reader.variant(2)? == 0 {
        let seq = reader.u32()?;
        let offset = reader.u64()?;
        let data = reader.bytes()?;
        let fin = if reader.option()? {
            let at = usize::try_from(reader.variant(3)?).map_err(|_| DecodeError::Tag)?;
            Some(*Fin::ALL.get(at).ok_or(DecodeError::Tag)?)
        } else {
            None
        };
        TunnelReply::Data {
            seq,
            offset,
            data,
            fin,
        }
    } else {
        let seq = reader.u32()?;
        let code = RejectCode::of_index(reader.u32()?).ok_or(DecodeError::Tag)?;
        let retryable = reader.bool()?;
        let detail = reader.string()?;
        TunnelReply::Rejected {
            seq,
            code,
            retryable,
            detail,
        }
    };
    reader.finish()?;
    Ok(reply)
}

pub fn encode_tunnel_reply(reply: &TunnelReply<'_>, out: &mut Vec<u8>) {
    let mut writer = Writer::versioned(out);
    match reply {
        TunnelReply::Data {
            seq,
            offset,
            data,
            fin,
        } => {
            writer.u32(0).u32(*seq).u64(*offset).bytes(data);
            match fin {
                None => writer.u8(0),
                Some(fin) => writer.u8(1).u32(match fin {
                    Fin::Eof => 0,
                    Fin::NeedSurbs => 1,
                    Fin::Expired => 2,
                }),
            };
        }
        TunnelReply::Rejected {
            seq,
            code,
            retryable,
            detail,
        } => {
            writer
                .u32(1)
                .u32(*seq)
                .u32(code.index())
                .bool(*retryable)
                .bytes(detail.as_bytes());
        }
    }
}

pub fn encode_service_response(request_id: u64, message_id: u64, data: &[u8], out: &mut Vec<u8>) {
    let mut writer = Writer::versioned(out);
    writer
        .u32(RELAYER_SERVICE_RESPONSE)
        .u64(request_id)
        .u64(message_id)
        .u32(1)
        .u32(0)
        .bytes(data)
        .u8(0);
}

#[cfg(feature = "node")]
#[derive(Debug, PartialEq, Eq)]
pub enum Relayer<'a> {
    AnonymousRequest {
        inner: &'a [u8],
        surbs: &'a [u8],
        count: usize,
    },
    Fragment(Fragment<'a>),
}

#[cfg(feature = "node")]
pub fn decode_padded_relayer(body: &[u8], max: usize) -> Result<Relayer<'_>, DecodeError> {
    if body.len() > max {
        return Err(DecodeError::Length);
    }
    let mut reader = Reader::versioned(body)?;
    match reader.variant(RELAYER_VARIANTS)? {
        RELAYER_ANONYMOUS_REQUEST => {
            let inner = reader.bytes()?;
            let count = reader.u64()?;
            let count = usize::try_from(count).map_err(|_| DecodeError::Length)?;
            let surbs = reader.rest();
            let mut used = 0;
            // Bound: each turn consumes one encoded SURB of at least its header's length.
            for _ in 0..count {
                let rest = surbs.get(used..).ok_or(DecodeError::Short)?;
                let (_, len) = Surb::decode(rest).ok_or(DecodeError::Short)?;
                used += len;
            }
            let (surbs, padding) = surbs.split_at(used);
            if padding.iter().any(|byte| *byte != 0) {
                return Err(DecodeError::Trailing);
            }
            Ok(Relayer::AnonymousRequest {
                inner,
                surbs,
                count,
            })
        }
        RELAYER_FRAGMENT => {
            let fragment = read_fragment(&mut reader)?;
            reader.finish_zero_padded()?;
            Ok(Relayer::Fragment(fragment))
        }
        _ => Err(DecodeError::Tag),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedTunnelRequest {
    pub tunnel_id: [u8; TUNNEL_ID_LEN],
    pub seq: u32,
    pub open: Option<(String, u16)>,
    pub ack_offset: u64,
    pub data: Vec<u8>,
    pub close: bool,
    pub hold_ms: u32,
}

pub fn decode_tunnel_request(bytes: &[u8]) -> Result<DecodedTunnelRequest, DecodeError> {
    let mut reader = Reader::versioned(bytes)?;
    if reader.variant(SERVICE_VARIANTS)? != SERVICE_TUNNEL_V1 {
        return Err(DecodeError::Tag);
    }
    let tunnel_id = reader.array()?;
    let seq = reader.u32()?;
    let open = if reader.option()? {
        Some((reader.string()?, reader.u16()?))
    } else {
        None
    };
    let request = DecodedTunnelRequest {
        tunnel_id,
        seq,
        open,
        ack_offset: reader.u64()?,
        data: reader.bytes()?.to_vec(),
        close: reader.bool()?,
        hold_ms: reader.u32()?,
    };
    reader.finish()?;
    Ok(request)
}
