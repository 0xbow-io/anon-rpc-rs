#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DerError {
    Malformed,
    IntegerTooLarge,
    BufferTooShort,
}

impl core::fmt::Display for DerError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Malformed => "not a DER Ecdsa-Sig-Value",
            Self::IntegerTooLarge => "an integer is wider than the curve's scalars",
            Self::BufferTooShort => "the buffer is shorter than the encoding",
        })
    }
}

impl core::error::Error for DerError {}

const TAG_SEQUENCE: u8 = 0x30;
const TAG_INTEGER: u8 = 0x02;
const MAX_LENGTH_OCTETS: usize = 2;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_length_spec` proves every index in range"
)]
const fn decode_length(bytes: &[u8], at: usize) -> Result<(usize, usize), DerError> {
    if at >= bytes.len() {
        return Err(DerError::Malformed);
    }
    let first = bytes[at];
    if first < 0x80 {
        return Ok((first as usize, at + 1));
    }
    let count = (first - 0x80) as usize;
    if count == 0 || count > MAX_LENGTH_OCTETS || count > bytes.len() - (at + 1) {
        return Err(DerError::Malformed);
    }
    if bytes[at + 1] == 0 {
        return Err(DerError::Malformed);
    }
    let mut length = 0usize;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `count`, at most `MAX_LENGTH_OCTETS`.
    while i < count {
        length = (length << 8) | bytes[at + 1 + i] as usize;
        i += 1;
    }
    if length < 0x80 {
        return Err(DerError::Malformed);
    }
    Ok((length, at + 1 + count))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_tlv_spec` proves every index in range"
)]
const fn decode_tlv(bytes: &[u8], at: usize, tag: u8) -> Result<(usize, usize), DerError> {
    if at >= bytes.len() || bytes[at] != tag {
        return Err(DerError::Malformed);
    }
    let (length, start) = match decode_length(bytes, at + 1) {
        Ok(found) => found,
        Err(error) => return Err(error),
    };
    if length > bytes.len() - start {
        return Err(DerError::Malformed);
    }
    Ok((start, start + length))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `right_align_spec` proves every index in range"
)]
const fn right_align<const N: usize>(bytes: &[u8], start: usize, end: usize) -> [u8; N] {
    let mut out = [0u8; N];
    let offset = N - (end - start);
    let mut i = start;
    // Bound: `i` rises by one each pass and stops at `end`.
    while i < end {
        out[offset + (i - start)] = bytes[i];
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_integer_spec` proves every index in range"
)]
const fn decode_integer<const N: usize>(
    bytes: &[u8],
    start: usize,
    end: usize,
) -> Result<[u8; N], DerError> {
    if start == end || bytes[start] >= 0x80 {
        return Err(DerError::Malformed);
    }
    let mut first = start;
    if end - start >= 2 && bytes[start] == 0 {
        if bytes[start + 1] < 0x80 {
            return Err(DerError::Malformed);
        }
        first = start + 1;
    }
    if end - first > N {
        return Err(DerError::IntegerTooLarge);
    }
    Ok(right_align(bytes, first, end))
}

pub const fn decode_signature<const N: usize>(
    input: &[u8],
) -> Result<([u8; N], [u8; N]), DerError> {
    let (seq_start, seq_end) = match decode_tlv(input, 0, TAG_SEQUENCE) {
        Ok(found) => found,
        Err(error) => return Err(error),
    };
    if seq_end != input.len() {
        return Err(DerError::Malformed);
    }
    let (r_start, r_end) = match decode_tlv(input, seq_start, TAG_INTEGER) {
        Ok(found) => found,
        Err(error) => return Err(error),
    };
    let (s_start, s_end) = match decode_tlv(input, r_end, TAG_INTEGER) {
        Ok(found) => found,
        Err(error) => return Err(error),
    };
    if s_end != seq_end {
        return Err(DerError::Malformed);
    }
    let r = match decode_integer::<N>(input, r_start, r_end) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    let s = match decode_integer::<N>(input, s_start, s_end) {
        Ok(value) => value,
        Err(error) => return Err(error),
    };
    Ok((r, s))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `integer_span_spec` proves every index in range"
)]
const fn integer_span(value: &[u8]) -> (usize, bool) {
    let mut first = 0;
    // Bound: `first` rises by one each pass and stops at `value.len()`.
    while first + 1 < value.len() && value[first] == 0 {
        first += 1;
    }
    (first, value[first] >= 0x80)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `write_length_spec` proves every index in range"
)]
const fn write_length(out: &mut [u8], at: usize, length: usize) -> usize {
    let octets = (length as u64).to_le_bytes();
    if length < 0x80 {
        out[at] = octets[0];
        return at + 1;
    }
    if length < 0x100 {
        out[at] = 0x81;
        out[at + 1] = octets[0];
        return at + 2;
    }
    out[at] = 0x82;
    out[at + 1] = octets[1];
    out[at + 2] = octets[0];
    at + 3
}

const fn length_octets(length: usize) -> usize {
    if length < 0x80 {
        1
    } else if length < 0x100 {
        2
    } else {
        3
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `write_integer_spec` proves every index in range"
)]
const fn write_integer(out: &mut [u8], at: usize, value: &[u8]) -> usize {
    let (first, pad) = integer_span(value);
    let contents = value.len() - first + pad as usize;
    out[at] = TAG_INTEGER;
    let mut next = write_length(out, at + 1, contents);
    if pad {
        out[next] = 0;
        next += 1;
    }
    let mut i = first;
    // Bound: `i` rises by one each pass and stops at `value.len()`.
    while i < value.len() {
        out[next] = value[i];
        next += 1;
        i += 1;
    }
    next
}

const fn integer_length(value: &[u8]) -> usize {
    let (first, pad) = integer_span(value);
    let contents = value.len() - first + pad as usize;
    1 + length_octets(contents) + contents
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `encode_signature_spec` proves every index in range"
)]
pub const fn encode_signature(r: &[u8], s: &[u8], out: &mut [u8]) -> Result<usize, DerError> {
    assert!(
        !r.is_empty() && !s.is_empty(),
        "an integer has at least one octet"
    );
    let contents = integer_length(r) + integer_length(s);
    let total = 1 + length_octets(contents) + contents;
    if contents > 0xffff || out.len() < total {
        return Err(DerError::BufferTooShort);
    }
    out[0] = TAG_SEQUENCE;
    let at = write_length(out, 1, contents);
    let at = write_integer(out, at, r);
    let at = write_integer(out, at, s);
    assert!(at == total, "the encoding fills the length computed for it");
    Ok(total)
}
