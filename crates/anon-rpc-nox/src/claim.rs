use alloc::vec::Vec;

use crate::sphinx::{BODY_LEN, DELIVERY_ID_LEN};

pub const BATCH_VERSION: u8 = 1;
pub const BATCH_CONTENT_TYPE: &str = "application/vnd.nox.claim-batch";
pub const IDS_MAX: usize = 128;
pub const ID_TEXT_MAX: usize = 64;
pub const REPLY_PREFIX: &[u8] = b"reply-0-";
pub const RECLAIMED: u8 = 1;
pub const WAIT_MS_MAX: u32 = 20_000;
const HEX: &[u8; 16] = b"0123456789abcdef";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchError {
    Empty,
    Version,
    Short,
    TooMany,
    IdLength,
    BadId,
    Flags,
    DataLength,
    Trailing,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Item<'a> {
    pub reclaimed: bool,
    pub id: [u8; DELIVERY_ID_LEN],
    pub data: &'a [u8],
}

pub struct Batch<'a> {
    rest: &'a [u8],
    left: u16,
}

pub fn read_batch(body: &[u8]) -> Result<Batch<'_>, BatchError> {
    let (version, rest) = body.split_first().ok_or(BatchError::Empty)?;
    if *version != BATCH_VERSION {
        return Err(BatchError::Version);
    }
    let count: [u8; 2] = rest
        .get(..2)
        .and_then(|count| count.try_into().ok())
        .ok_or(BatchError::Short)?;
    let left = u16::from_be_bytes(count);
    if usize::from(left) > IDS_MAX {
        return Err(BatchError::TooMany);
    }
    Ok(Batch {
        rest: rest.get(2..).unwrap_or_default(),
        left,
    })
}

impl<'a> Batch<'a> {
    fn take(&mut self, len: usize) -> Result<&'a [u8], BatchError> {
        if len > self.rest.len() {
            return Err(BatchError::Short);
        }
        let (head, rest) = self.rest.split_at(len);
        self.rest = rest;
        Ok(head)
    }

    fn take_array<const N: usize>(&mut self) -> Result<[u8; N], BatchError> {
        self.take(N)?.try_into().map_err(|_| BatchError::Short)
    }

    pub fn next_item(&mut self) -> Result<Option<Item<'a>>, BatchError> {
        if self.left == 0 {
            return if self.rest.is_empty() {
                Ok(None)
            } else {
                Err(BatchError::Trailing)
            };
        }
        self.left -= 1;
        let flags = self.take(1)?;
        if flags.first().is_some_and(|flags| flags & !RECLAIMED != 0) {
            return Err(BatchError::Flags);
        }
        let id_len = usize::from(u16::from_be_bytes(self.take_array()?));
        if id_len > ID_TEXT_MAX {
            return Err(BatchError::IdLength);
        }
        let id = parse_reply_id(self.take(id_len)?).ok_or(BatchError::BadId)?;
        let data_len = u32::from_be_bytes(self.take_array()?);
        let data_len = usize::try_from(data_len).map_err(|_| BatchError::DataLength)?;
        if data_len > BODY_LEN {
            return Err(BatchError::DataLength);
        }
        let data = self.take(data_len)?;
        Ok(Some(Item {
            reclaimed: flags.first().is_some_and(|flags| flags & RECLAIMED != 0),
            id,
            data,
        }))
    }
}

pub fn parse_reply_id(text: &[u8]) -> Option<[u8; DELIVERY_ID_LEN]> {
    let hex = text.strip_prefix(REPLY_PREFIX)?;
    if !lower_hex(hex) {
        return None;
    }
    decode_hex(hex)
}

fn lower_hex(hex: &[u8]) -> bool {
    let mut lower = true;
    let mut at = 0;
    // Bound: one turn for each byte of `hex`.
    while at < hex.len() {
        if let Some(digit) = hex.get(at) {
            lower &= matches!(digit, b'0'..=b'9' | b'a'..=b'f');
        }
        at += 1;
    }
    lower
}

pub fn decode_hex<const N: usize>(hex: &[u8]) -> Option<[u8; N]> {
    if hex.len() != 2 * N {
        return None;
    }
    let mut out = [0u8; N];
    let mut valid = true;
    let mut at = 0;
    // Bound: one turn for each of the `N` bytes.
    while at < N {
        let high = hex.get(2 * at).and_then(|digit| nibble(*digit));
        let low = hex.get(2 * at + 1).and_then(|digit| nibble(*digit));
        match (high, low, out.get_mut(at)) {
            (Some(high), Some(low), Some(byte)) => *byte = (high << 4) | low,
            _ => valid = false,
        }
        at += 1;
    }
    valid.then_some(out)
}

fn nibble(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        b'A'..=b'F' => Some(digit - b'A' + 10),
        _ => None,
    }
}

pub fn push_hex(out: &mut Vec<u8>, bytes: &[u8]) {
    for byte in bytes {
        out.push(HEX.get(usize::from(byte >> 4)).copied().unwrap_or(b'0'));
        out.push(HEX.get(usize::from(byte & 0x0f)).copied().unwrap_or(b'0'));
    }
}

fn push_ids(out: &mut Vec<u8>, ids: &[[u8; DELIVERY_ID_LEN]]) {
    out.push(b'[');
    for (at, id) in ids.iter().enumerate() {
        if at > 0 {
            out.push(b',');
        }
        out.push(b'"');
        push_hex(out, id);
        out.push(b'"');
    }
    out.push(b']');
}

pub fn claim_body(
    ids: &[[u8; DELIVERY_ID_LEN]],
    acks: &[[u8; DELIVERY_ID_LEN]],
    wait_ms: u32,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"{\"surb_ids\":");
    push_ids(
        &mut out,
        ids.get(..ids.len().min(IDS_MAX)).unwrap_or_default(),
    );
    out.extend_from_slice(b",\"encoding\":\"binary\",\"retain\":true,\"ack\":");
    push_ids(
        &mut out,
        acks.get(..acks.len().min(IDS_MAX)).unwrap_or_default(),
    );
    out.extend_from_slice(b",\"wait_ms\":");
    push_decimal(&mut out, u64::from(wait_ms.min(WAIT_MS_MAX)));
    out.push(b'}');
    out
}

pub fn push_decimal(out: &mut Vec<u8>, mut value: u64) {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    // Bound: a u64 has at most 20 decimal digits.
    loop {
        at -= 1;
        if let Some(digit) = digits.get_mut(at) {
            *digit = b'0' + (value % 10) as u8;
        }
        value /= 10;
        if value == 0 || at == 0 {
            break;
        }
    }
    out.extend_from_slice(digits.get(at..).unwrap_or_default());
}

#[cfg(feature = "node")]
pub fn write_batch(items: &[Item<'_>], out: &mut Vec<u8>) {
    out.push(BATCH_VERSION);
    let count = u16::try_from(items.len()).unwrap_or(u16::MAX);
    out.extend_from_slice(&count.to_be_bytes());
    for item in items.iter().take(usize::from(count)) {
        out.push(u8::from(item.reclaimed));
        let mut id = Vec::new();
        id.extend_from_slice(b"reply-0-");
        push_hex(&mut id, &item.id);
        let id_len = u16::try_from(id.len()).unwrap_or(0);
        out.extend_from_slice(&id_len.to_be_bytes());
        out.extend_from_slice(&id);
        let data_len = u32::try_from(item.data.len()).unwrap_or(0);
        out.extend_from_slice(&data_len.to_be_bytes());
        out.extend_from_slice(item.data);
    }
}
