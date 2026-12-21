pub const MAX_DEPTH: usize = 32;

pub const MAX_ELEMENTS: usize = 4096;

pub const MAX_TAG_NUMBER_OCTETS: usize = 4;

pub const MAX_ARC_BITS: u32 = 128;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DerError {
    Truncated,
    TagNotMinimal,
    TagNumberOverflow,
    IndefiniteLength,
    ReservedLength,
    LengthNotMinimal,
    LengthBeyondInput,
    TrailingData,
    DepthExceeded,
    TooManyElements,
    UnexpectedTag,
    ConstructedForm,
    PrimitiveForm,
    BooleanLength,
    BooleanValue,
    IntegerEmpty,
    IntegerNotMinimal,
    BitStringEmpty,
    UnusedBitsRange,
    UnusedBitsNonzero,
    NullNotEmpty,
    OidEmpty,
    OidNotMinimal,
    OidTruncated,
    OidArcOverflow,
    TimeFormat,
    TimeRange,
    StringCharacter,
    Utf8Invalid,
    SetOfUnsorted,
    ExplicitDefault,
    NamedBitsTrailingZero,
}

impl DerError {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Truncated => "truncated",
            Self::TagNotMinimal => "tagNotMinimal",
            Self::TagNumberOverflow => "tagNumberOverflow",
            Self::IndefiniteLength => "indefiniteLength",
            Self::ReservedLength => "reservedLength",
            Self::LengthNotMinimal => "lengthNotMinimal",
            Self::LengthBeyondInput => "lengthBeyondInput",
            Self::TrailingData => "trailingData",
            Self::DepthExceeded => "depthExceeded",
            Self::TooManyElements => "tooManyElements",
            Self::UnexpectedTag => "unexpectedTag",
            Self::ConstructedForm => "constructedForm",
            Self::PrimitiveForm => "primitiveForm",
            Self::BooleanLength => "booleanLength",
            Self::BooleanValue => "booleanValue",
            Self::IntegerEmpty => "integerEmpty",
            Self::IntegerNotMinimal => "integerNotMinimal",
            Self::BitStringEmpty => "bitStringEmpty",
            Self::UnusedBitsRange => "unusedBitsRange",
            Self::UnusedBitsNonzero => "unusedBitsNonzero",
            Self::NullNotEmpty => "nullNotEmpty",
            Self::OidEmpty => "oidEmpty",
            Self::OidNotMinimal => "oidNotMinimal",
            Self::OidTruncated => "oidTruncated",
            Self::OidArcOverflow => "oidArcOverflow",
            Self::TimeFormat => "timeFormat",
            Self::TimeRange => "timeRange",
            Self::StringCharacter => "stringCharacter",
            Self::Utf8Invalid => "utf8Invalid",
            Self::SetOfUnsorted => "setOfUnsorted",
            Self::ExplicitDefault => "explicitDefault",
            Self::NamedBitsTrailingZero => "namedBitsTrailingZero",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Universal,
    Application,
    ContextSpecific,
    Private,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tag {
    pub class: Class,
    pub constructed: bool,
    pub number: u32,
}

impl Tag {
    pub const fn universal(number: u32) -> Self {
        Self {
            class: Class::Universal,
            constructed: false,
            number,
        }
    }

    pub const fn context(number: u32) -> Self {
        Self {
            class: Class::ContextSpecific,
            constructed: false,
            number,
        }
    }

    pub const fn context_constructed(number: u32) -> Self {
        Self {
            class: Class::ContextSpecific,
            constructed: true,
            number,
        }
    }
}

pub const BOOLEAN: Tag = Tag::universal(1);
pub const INTEGER: Tag = Tag::universal(2);
pub const BIT_STRING: Tag = Tag::universal(3);
pub const OCTET_STRING: Tag = Tag::universal(4);
pub const NULL: Tag = Tag::universal(5);
pub const OID: Tag = Tag::universal(6);
pub const RELATIVE_OID: Tag = Tag::universal(13);
pub const UTC_TIME: Tag = Tag::universal(23);
pub const GENERALIZED_TIME: Tag = Tag::universal(24);
pub const SEQUENCE: Tag = Tag {
    class: Class::Universal,
    constructed: true,
    number: 16,
};
pub const SET: Tag = Tag {
    class: Class::Universal,
    constructed: true,
    number: 17,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tlv {
    pub tag: Tag,
    pub start: usize,
    pub contents: usize,
    pub end: usize,
}

const CLASSES: [Class; 4] = [
    Class::Universal,
    Class::Application,
    Class::ContextSpecific,
    Class::Private,
];

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_tag_spec` proves every index in range"
)]
#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
#[inline(always)]
pub fn decode_tag(input: &[u8], pos: usize) -> Result<(Tag, usize), DerError> {
    if pos >= input.len() {
        return Err(DerError::Truncated);
    }
    let first = input[pos];
    let class = CLASSES[usize::from(first >> 6)];
    let constructed = first & 0x20 != 0;
    let low = first & 0x1f;
    if low < 31 {
        let tag = Tag {
            class,
            constructed,
            number: u32::from(low),
        };
        return Ok((tag, pos + 1));
    }
    if pos + 1 >= input.len() {
        return Err(DerError::Truncated);
    }
    if input[pos + 1] == 0x80 {
        return Err(DerError::TagNotMinimal);
    }
    let (number, next) = high_tag_number(input, pos + 1)?;
    if number < 31 {
        return Err(DerError::TagNotMinimal);
    }
    Ok((
        Tag {
            class,
            constructed,
            number,
        },
        next,
    ))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `high_tag_number_spec` proves every index in range"
)]
fn high_tag_number(input: &[u8], pos: usize) -> Result<(u32, usize), DerError> {
    let mut number: u32 = 0;
    let mut i = 0;
    while i < MAX_TAG_NUMBER_OCTETS {
        if pos + i >= input.len() {
            return Err(DerError::Truncated);
        }
        let octet = input[pos + i];
        number = (number << 7) | u32::from(octet & 0x7f);
        if octet < 0x80 {
            return Ok((number, pos + i + 1));
        }
        i += 1;
    }
    Err(DerError::TagNumberOverflow)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_length_spec` proves every index in range"
)]
#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
#[inline(always)]
pub fn decode_length(input: &[u8], pos: usize) -> Result<(usize, usize), DerError> {
    if pos >= input.len() {
        return Err(DerError::Truncated);
    }
    let first = input[pos];
    if first < 0x80 {
        return Ok((usize::from(first), pos + 1));
    }
    if first == 0x80 {
        return Err(DerError::IndefiniteLength);
    }
    if first == 0xff {
        return Err(DerError::ReservedLength);
    }
    let count = usize::from(first & 0x7f);
    if input.len() - (pos + 1) < count {
        return Err(DerError::Truncated);
    }
    if input[pos + 1] == 0 {
        return Err(DerError::LengthNotMinimal);
    }
    let mut length: usize = 0;
    let mut i = 0;
    // Bound: `count` is at most 126, the long form's octet count.
    while i < count {
        length = length
            .saturating_mul(256)
            .saturating_add(usize::from(input[pos + 1 + i]));
        i += 1;
    }
    if length < 128 {
        return Err(DerError::LengthNotMinimal);
    }
    Ok((length, pos + 1 + count))
}

#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
#[inline(always)]
pub fn read_tlv(input: &[u8], pos: usize) -> Result<Tlv, DerError> {
    let (tag, after_tag) = decode_tag(input, pos)?;
    let (length, contents) = decode_length(input, after_tag)?;
    if input.len() - contents < length {
        return Err(DerError::LengthBeyondInput);
    }
    Ok(Tlv {
        tag,
        start: pos,
        contents,
        end: contents + length,
    })
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_boolean_spec` proves every index in range"
)]
pub fn decode_boolean(contents: &[u8]) -> Result<bool, DerError> {
    if contents.len() != 1 {
        return Err(DerError::BooleanLength);
    }
    match contents[0] {
        0xff => Ok(true),
        0 => Ok(false),
        _ => Err(DerError::BooleanValue),
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `check_integer_spec` proves every index in range"
)]
#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
#[inline(always)]
pub fn check_integer(contents: &[u8]) -> Result<(), DerError> {
    if contents.is_empty() {
        return Err(DerError::IntegerEmpty);
    }
    if contents.len() >= 2 {
        let (b0, b1) = (contents[0], contents[1]);
        if (b0 == 0 && b1 < 0x80) || (b0 == 0xff && b1 >= 0x80) {
            return Err(DerError::IntegerNotMinimal);
        }
    }
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_negative_spec` proves every index in range"
)]
pub fn integer_is_negative(contents: &[u8]) -> bool {
    !contents.is_empty() && contents[0] >= 0x80
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `integer_to_u128_spec` proves every index in range"
)]
pub fn integer_to_u128(contents: &[u8]) -> Option<u128> {
    if integer_is_negative(contents) {
        return None;
    }
    let mut start = 0;
    if contents.len() > 1 && contents[0] == 0 {
        start = 1;
    }
    if contents.len() - start > 16 {
        return None;
    }
    let mut value: u128 = 0;
    let mut i = start;
    // Bound: at most 17 octets, checked above.
    while i < contents.len() {
        value = (value << 8) | u128::from(contents[i]);
        i += 1;
    }
    Some(value)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitString<'a> {
    pub unused: u8,
    pub bytes: &'a [u8],
}

pub fn decode_bit_string(contents: &[u8]) -> Result<BitString<'_>, DerError> {
    let Some((&unused, bytes)) = contents.split_first() else {
        return Err(DerError::BitStringEmpty);
    };
    if unused > 7 || (bytes.is_empty() && unused != 0) {
        return Err(DerError::UnusedBitsRange);
    }
    if let Some(&last) = bytes.last()
        && u32::from(last) % (1u32 << unused) != 0
    {
        return Err(DerError::UnusedBitsNonzero);
    }
    Ok(BitString { unused, bytes })
}

impl<'a> BitString<'a> {
    pub fn octets(&self) -> Option<&'a [u8]> {
        if self.unused == 0 {
            Some(self.bytes)
        } else {
            None
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `bit_spec` proves every index in range"
    )]
    pub fn bit(&self, i: usize) -> bool {
        let octet = i / 8;
        let shift = 7 - i % 8;
        if octet >= self.bytes.len()
            || (octet == self.bytes.len() - 1 && shift < usize::from(self.unused))
        {
            return false;
        }
        (self.bytes[octet] >> shift) & 1 == 1
    }

    pub fn named_bits_minimal(&self) -> bool {
        match self.bytes.last() {
            None => true,
            Some(&last) => (last >> self.unused) & 1 == 1,
        }
    }
}

pub(crate) fn same_octets(a: &[u8], b: &[u8]) -> bool {
    a == b
}

pub fn decode_null(contents: &[u8]) -> Result<(), DerError> {
    if contents.is_empty() {
        Ok(())
    } else {
        Err(DerError::NullNotEmpty)
    }
}

const ARC_SHIFT_LIMIT: u128 = 1 << (MAX_ARC_BITS - 7);

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `subidentifier_at_spec` proves every index in range"
)]
pub fn subidentifier_at(contents: &[u8], pos: usize) -> Result<(u128, usize), DerError> {
    assert!(
        pos < contents.len(),
        "a subidentifier starts inside the contents"
    );
    if contents[pos] == 0x80 {
        return Err(DerError::OidNotMinimal);
    }
    let mut value: u128 = 0;
    let mut i = pos;
    // Bound: one step per contents octet.
    while i < contents.len() {
        let octet = contents[i];
        if value >= ARC_SHIFT_LIMIT {
            return Err(DerError::OidArcOverflow);
        }
        value = (value << 7) | u128::from(octet & 0x7f);
        i += 1;
        if octet < 0x80 {
            return Ok((value, i));
        }
    }
    Err(DerError::OidTruncated)
}

#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
#[inline(always)]
pub fn check_oid(contents: &[u8]) -> Result<(), DerError> {
    if contents.is_empty() {
        return Err(DerError::OidEmpty);
    }
    let mut pos = 0;
    // Bound: each subidentifier consumes at least one octet.
    while pos < contents.len() {
        let (_, next) = subidentifier_at(contents, pos)?;
        pos = next;
    }
    Ok(())
}

pub fn check_relative_oid(contents: &[u8]) -> Result<(), DerError> {
    check_oid(contents)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DateTime {
    pub year: u16,
    pub month: u8,
    pub day: u8,
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
}

pub const fn is_leap(year: u16) -> bool {
    year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400))
}

pub const fn days_in_month(year: u16, month: u8) -> u8 {
    match month {
        2 if is_leap(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

impl DateTime {
    pub fn seconds(&self) -> u64 {
        let (y, m) = if self.month <= 2 {
            (
                u64::from(self.year.saturating_sub(1)),
                u64::from(self.month) + 9,
            )
        } else {
            (u64::from(self.year), u64::from(self.month) - 3)
        };
        let day = u64::from(self.day.saturating_sub(1));
        let days = 365 * y + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 + day;
        86_400 * days
            + 3_600 * u64::from(self.hour)
            + 60 * u64::from(self.minute)
            + u64::from(self.second)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `two_digits_spec` proves every index in range"
)]
fn two_digits(contents: &[u8], pos: usize) -> Option<u8> {
    let (a, b) = (contents[pos], contents[pos + 1]);
    if a.is_ascii_digit() && b.is_ascii_digit() {
        Some(10 * (a - b'0') + (b - b'0'))
    } else {
        None
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_time_tail_spec` proves every index in range"
)]
fn decode_time_tail(year: u16, tail: &[u8]) -> Result<DateTime, DerError> {
    if tail.len() != 11 || tail[10] != b'Z' {
        return Err(DerError::TimeFormat);
    }
    let mut fields = [0u8; 5];
    let mut i = 0;
    // Bound: five two-digit fields.
    while i < fields.len() {
        fields[i] = two_digits(tail, 2 * i).ok_or(DerError::TimeFormat)?;
        i += 1;
    }
    let t = DateTime {
        year,
        month: fields[0],
        day: fields[1],
        hour: fields[2],
        minute: fields[3],
        second: fields[4],
    };
    if t.month < 1
        || t.month > 12
        || t.day < 1
        || t.day > days_in_month(year, t.month)
        || t.hour > 23
        || t.minute > 59
        || t.second > 59
    {
        return Err(DerError::TimeRange);
    }
    Ok(t)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_utc_time_spec` proves every index in range"
)]
pub fn decode_utc_time(contents: &[u8]) -> Result<DateTime, DerError> {
    if contents.len() != 13 {
        return Err(DerError::TimeFormat);
    }
    let yy = u16::from(two_digits(contents, 0).ok_or(DerError::TimeFormat)?);
    let year = if yy >= 50 { 1900 + yy } else { 2000 + yy };
    decode_time_tail(year, &contents[2..])
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_generalized_time_spec` proves every index in range"
)]
pub fn decode_generalized_time(contents: &[u8]) -> Result<DateTime, DerError> {
    if contents.len() != 15 {
        return Err(DerError::TimeFormat);
    }
    let hi = u16::from(two_digits(contents, 0).ok_or(DerError::TimeFormat)?);
    let lo = u16::from(two_digits(contents, 2).ok_or(DerError::TimeFormat)?);
    decode_time_tail(100 * hi + lo, &contents[4..])
}

pub const fn is_printable(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b' ' | b'\'' | b'(' | b')' | b'+' | b',' | b'-' | b'.' | b'/' | b':' | b'=' | b'?'
        )
}

pub const STRING_TYPES: [u32; 8] = [12, 18, 19, 20, 22, 26, 28, 30];

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_string_type_spec` proves every index in range"
)]
pub fn is_string_type(number: u32) -> bool {
    let mut i = 0;
    // Bound: the eight string types.
    while i < STRING_TYPES.len() {
        if STRING_TYPES[i] == number {
            return true;
        }
        i += 1;
    }
    false
}

fn utf8_lead(lead: u8) -> Option<(usize, u32, u32)> {
    match lead {
        0xc0..=0xdf => Some((1, u32::from(lead & 0x1f), 0x80)),
        0xe0..=0xef => Some((2, u32::from(lead & 0x0f), 0x800)),
        0xf0..=0xf7 => Some((3, u32::from(lead & 0x07), 0x1_0000)),
        _ => None,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `utf8_at_spec` proves every index in range"
)]
fn utf8_at(contents: &[u8], pos: usize) -> Option<(u32, usize)> {
    let lead = contents[pos];
    if lead < 0x80 {
        return Some((u32::from(lead), 1));
    }
    let (len, init, minimum) = utf8_lead(lead)?;
    if contents.len() - (pos + 1) < len {
        return None;
    }
    let mut cp = init;
    let mut continuation = true;
    let mut i = 0;
    // Bound: at most three continuation octets.
    while i < len {
        let b = contents[pos + 1 + i];
        continuation &= b & 0xc0 == 0x80;
        cp = (cp << 6) | u32::from(b & 0x3f);
        i += 1;
    }
    if !continuation || cp < minimum || cp > 0x10_ffff || (0xd800..=0xdfff).contains(&cp) {
        return None;
    }
    Some((cp, len + 1))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `check_string_spec` proves every index in range"
)]
pub fn code_point_at(number: u32, contents: &[u8], pos: usize) -> Option<(u32, usize)> {
    match number {
        12 => utf8_at(contents, pos),
        28 if contents.len() - pos >= 4 => Some((
            u32::from_be_bytes([
                contents[pos],
                contents[pos + 1],
                contents[pos + 2],
                contents[pos + 3],
            ]),
            4,
        )),
        30 if contents.len() - pos >= 2 => Some((
            u32::from(u16::from_be_bytes([contents[pos], contents[pos + 1]])),
            2,
        )),
        28 | 30 => None,
        _ => Some((u32::from(contents[pos]), 1)),
    }
}

fn in_charset(number: u32, cp: u32) -> bool {
    match number {
        18 => cp == 0x20 || (0x30..=0x39).contains(&cp),
        19 => u8::try_from(cp).is_ok_and(is_printable),
        22 => cp < 0x80,
        26 => (0x20..=0x7e).contains(&cp),
        28 => cp <= 0x10_ffff && !(0xd800..=0xdfff).contains(&cp),
        30 => !(0xd800..=0xdfff).contains(&cp),
        _ => true,
    }
}

/// For each character below `0x80`, a bit for each set that holds it: `ASCII_NUMERIC`,
/// `ASCII_PRINTABLE`, `ASCII_VISIBLE` and `ASCII_ANY`.
const ASCII_SETS: [u8; 128] = [
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
    15, 12, 12, 12, 12, 12, 12, 14, 14, 14, 12, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15,
    15, 15, 14, 12, 12, 14, 12, 14, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
    14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 14, 14,
    14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 12, 12, 12, 8,
];
const ASCII_NUMERIC: u8 = 1;
const ASCII_PRINTABLE: u8 = 2;
const ASCII_VISIBLE: u8 = 4;
const ASCII_ANY: u8 = 8;

/// The bit of `ASCII_SETS` that gives `in_charset` for the string type `number` on characters
/// below `0x80`.
fn ascii_bit(number: u32) -> u8 {
    match number {
        18 => ASCII_NUMERIC,
        19 => ASCII_PRINTABLE,
        26 => ASCII_VISIBLE,
        _ => ASCII_ANY,
    }
}

/// `in_charset` for the string type `number`, whose bit is `bit` (`ascii_bit`), and a character `b`
/// below `0x80`. The types of `ASCII_ANY` hold every such character and read no table.
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `in_ascii_set_spec` proves the index in range"
)]
fn in_ascii_set(bit: u8, b: u8) -> bool {
    bit == ASCII_ANY || ASCII_SETS[usize::from(b & 0x7f)] & bit != 0
}

fn is_wide_string(number: u32) -> bool {
    matches!(number, 28 | 30)
}

pub fn check_string(number: u32, contents: &[u8]) -> Option<Result<(), DerError>> {
    if !is_string_type(number) {
        return None;
    }
    let bad = if number == 12 {
        DerError::Utf8Invalid
    } else {
        DerError::StringCharacter
    };
    if (number == 28 && !contents.len().is_multiple_of(4))
        || (number == 30 && !contents.len().is_multiple_of(2))
    {
        return Some(Err(bad));
    }
    if chars_in_set(number, contents, is_wide_string(number)) {
        Some(Ok(()))
    } else {
        Some(Err(bad))
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `check_string_spec` proves every index in range"
)]
fn chars_in_set(number: u32, contents: &[u8], wide: bool) -> bool {
    let bit = ascii_bit(number);
    let mut pos = 0;
    // Bound: each step consumes at least one octet.
    while pos < contents.len() {
        if !wide && contents[pos] < 0x80 {
            if !in_ascii_set(bit, contents[pos]) {
                return false;
            }
            pos += 1;
        } else {
            match code_point_at(number, contents, pos) {
                Some((cp, len)) if in_charset(number, cp) => pos += len,
                _ => return false,
            }
        }
    }
    true
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `padded_le_spec` proves every index in range"
)]
pub fn padded_le(a: &[u8], b: &[u8]) -> bool {
    let mut i = 0;
    // Bound: one step per octet of `a`.
    while i < a.len() {
        let other = if i < b.len() { b[i] } else { 0 };
        if a[i] != other {
            return a[i] < other;
        }
        i += 1;
    }
    true
}
