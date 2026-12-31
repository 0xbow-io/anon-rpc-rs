use alloc::vec::Vec;
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use crate::wire::Reader;

pub const NAME_LEN_MAX: usize = 253;
pub const LABEL_LEN_MAX: usize = 63;
pub const QUERY_LEN_MAX: usize = HEADER_LEN + NAME_LEN_MAX + 2 + 4 + EXTENSION.len();
pub const RESPONSE_LEN_MAX: usize = 1_232;
pub const ADDRESSES_MAX: usize = 8;
const HEADER_LEN: usize = 12;
const EXTENSION: [u8; 11] = [0, 0, 41, 0x04, 0xd0, 0, 0, 0, 0, 0, 0];
const RECORDS_MAX: u16 = 64;
const LABELS_MAX: usize = 128;
const CLASS_INTERNET: u16 = 1;
const FLAG_RESPONSE: u16 = 0x8000;
const FLAG_TRUNCATED: u16 = 0x0200;
const FLAGS_QUERY: u16 = 0x0100;
const CODE_MASK: u16 = 0x000f;
const CODE_NO_NAME: u16 = 3;
const POINTER: u8 = 0xc0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    V4,
    V6,
}

impl Family {
    fn code(self) -> u16 {
        match self {
            Family::V4 => 1,
            Family::V6 => 28,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DnsError {
    Name,
    NotOurs,
    Malformed,
    NotFound,
    Failed(u8),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answer {
    pub addresses: Vec<IpAddr>,
    pub ttl_seconds: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Query {
    bytes: Vec<u8>,
    question_len: usize,
    family: Family,
}

impl Query {
    pub fn new(id: u16, host: &str, family: Family) -> Result<Query, DnsError> {
        let host = host.strip_suffix('.').unwrap_or(host);
        if host.is_empty() || host.len() > NAME_LEN_MAX {
            return Err(DnsError::Name);
        }
        let mut bytes = Vec::new();
        for word in [id, FLAGS_QUERY, 1, 0, 0, 1] {
            bytes.extend_from_slice(&u16::to_be_bytes(word));
        }
        for label in host.split('.') {
            put_label(&mut bytes, label)?;
        }
        bytes.push(0);
        bytes.extend_from_slice(&family.code().to_be_bytes());
        bytes.extend_from_slice(&CLASS_INTERNET.to_be_bytes());
        let question_len = bytes.len() - HEADER_LEN;
        bytes.extend_from_slice(&EXTENSION);
        Ok(Query {
            bytes,
            question_len,
            family,
        })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn family(&self) -> Family {
        self.family
    }

    pub fn read(&self, message: &[u8]) -> Result<Answer, DnsError> {
        if message.len() > RESPONSE_LEN_MAX {
            return Err(DnsError::Malformed);
        }
        let asked = self.bytes.get(HEADER_LEN..).unwrap_or_default();
        let asked = asked.get(..self.question_len).unwrap_or_default();
        let mut reader = Reader::new(message);
        let id: [u8; 2] = take(&mut reader)?;
        let flags = word(&mut reader)?;
        let questions = word(&mut reader)?;
        let answers = word(&mut reader)?;
        let _rest: [u8; 4] = take(&mut reader)?;
        let question = reader.take(self.question_len);
        let echoed = question.is_ok_and(|question| question.eq_ignore_ascii_case(asked));
        let ours = self.bytes.first_chunk() == Some(&id);
        if !ours || !echoed || flags & FLAG_RESPONSE == 0 || questions != 1 {
            return Err(DnsError::NotOurs);
        }
        if flags & FLAG_TRUNCATED != 0 || answers > RECORDS_MAX {
            return Err(DnsError::Malformed);
        }
        match flags & CODE_MASK {
            0 => read_records(&mut reader, answers, self.family),
            CODE_NO_NAME => Err(DnsError::NotFound),
            code => Err(DnsError::Failed(code.to_be_bytes()[1])),
        }
    }
}

fn put_label(out: &mut Vec<u8>, label: &str) -> Result<(), DnsError> {
    let len = u8::try_from(label.len()).map_err(|_| DnsError::Name)?;
    let plain = label
        .bytes()
        .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_');
    if label.is_empty() || label.len() > LABEL_LEN_MAX || !plain {
        return Err(DnsError::Name);
    }
    out.push(len);
    out.extend_from_slice(label.as_bytes());
    Ok(())
}

fn take<const N: usize>(reader: &mut Reader<'_>) -> Result<[u8; N], DnsError> {
    reader.array().map_err(|_| DnsError::Malformed)
}

fn word(reader: &mut Reader<'_>) -> Result<u16, DnsError> {
    take(reader).map(u16::from_be_bytes)
}

fn skip_name(reader: &mut Reader<'_>) -> Result<(), DnsError> {
    for _ in 0..LABELS_MAX {
        let [len] = take(reader)?;
        if len == 0 {
            return Ok(());
        }
        if len & POINTER == POINTER {
            let [_] = take(reader)?;
            return Ok(());
        }
        if len & POINTER != 0 {
            return Err(DnsError::Malformed);
        }
        reader
            .take(usize::from(len))
            .map_err(|_| DnsError::Malformed)?;
    }
    Err(DnsError::Malformed)
}

fn read_records(reader: &mut Reader<'_>, answers: u16, family: Family) -> Result<Answer, DnsError> {
    let mut found = Answer {
        addresses: Vec::new(),
        ttl_seconds: u32::MAX,
    };
    for _ in 0..answers {
        skip_name(reader)?;
        let (kind, class) = (word(reader)?, word(reader)?);
        let ttl = u32::from_be_bytes(take(reader)?);
        let len = usize::from(word(reader)?);
        let data = reader.take(len).map_err(|_| DnsError::Malformed)?;
        found.ttl_seconds = found.ttl_seconds.min(ttl);
        if kind != family.code() || class != CLASS_INTERNET {
            continue;
        }
        let address = match family {
            Family::V4 => <[u8; 4]>::try_from(data).map(|raw| IpAddr::V4(Ipv4Addr::from(raw))),
            Family::V6 => <[u8; 16]>::try_from(data).map(|raw| IpAddr::V6(Ipv6Addr::from(raw))),
        };
        let address = address.map_err(|_| DnsError::Malformed)?;
        if found.addresses.len() < ADDRESSES_MAX {
            found.addresses.push(address);
        }
    }
    Ok(found)
}
