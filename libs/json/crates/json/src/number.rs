use std::fmt;

use crate::scan;

#[derive(Clone, Copy, PartialEq)]
pub struct Number {
    n: N,
}

#[derive(Clone, Copy, PartialEq)]
enum N {
    PosInt(u64),
    NegInt(i64),
    Float(f64),
}

impl Eq for Number {}

impl std::hash::Hash for Number {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self.n {
            N::PosInt(value) => value.hash(state),
            N::NegInt(value) => value.hash(state),
            N::Float(value) => {
                if value == 0.0 {
                    0.0_f64.to_bits().hash(state);
                } else {
                    value.to_bits().hash(state);
                }
            }
        }
    }
}

impl Number {
    #[must_use]
    pub const fn is_i64(&self) -> bool {
        match self.n {
            N::PosInt(value) => value <= i64::MAX.unsigned_abs(),
            N::NegInt(_) => true,
            N::Float(_) => false,
        }
    }

    #[must_use]
    pub const fn is_u64(&self) -> bool {
        matches!(self.n, N::PosInt(_))
    }

    #[must_use]
    pub const fn is_f64(&self) -> bool {
        matches!(self.n, N::Float(_))
    }

    #[must_use]
    pub fn as_i64(&self) -> Option<i64> {
        match self.n {
            N::PosInt(value) => i64::try_from(value).ok(),
            N::NegInt(value) => Some(value),
            N::Float(_) => None,
        }
    }

    #[must_use]
    pub const fn as_u64(&self) -> Option<u64> {
        match self.n {
            N::PosInt(value) => Some(value),
            N::NegInt(_) | N::Float(_) => None,
        }
    }

    #[must_use]
    #[expect(
        clippy::cast_precision_loss,
        reason = "serde_json values an integer as the nearest f64"
    )]
    pub const fn as_f64(&self) -> Option<f64> {
        Some(match self.n {
            N::PosInt(value) => value as f64,
            N::NegInt(value) => value as f64,
            N::Float(value) => value,
        })
    }

    #[must_use]
    pub const fn from_f64(value: f64) -> Option<Self> {
        if value.is_finite() {
            Some(Self { n: N::Float(value) })
        } else {
            None
        }
    }

    #[must_use]
    pub fn from_u128(value: u128) -> Option<Self> {
        u64::try_from(value).ok().map(Self::from)
    }

    #[must_use]
    pub fn from_i128(value: i128) -> Option<Self> {
        if let Ok(value) = u64::try_from(value) {
            return Some(Self::from(value));
        }
        i64::try_from(value).ok().map(Self::from)
    }

    pub(crate) const fn unexpected(&self) -> crate::error::Unexpected<'static> {
        match self.n {
            N::PosInt(value) => crate::error::Unexpected::Unsigned(value),
            N::NegInt(value) => crate::error::Unexpected::Signed(value),
            N::Float(value) => crate::error::Unexpected::Float(value),
        }
    }

    pub(crate) const fn num(&self) -> Num {
        match self.n {
            N::PosInt(value) => Num::U64(value),
            N::NegInt(value) => Num::I64(value),
            N::Float(value) => Num::F64(value),
        }
    }

    pub(crate) fn write(&self, out: &mut String) {
        match self.n {
            N::PosInt(value) => write_u64(out, value),
            N::NegInt(value) => write_i64(out, value),
            N::Float(value) => write_finite_f64(out, value),
        }
    }

    pub(crate) fn text_len(&self) -> usize {
        let digits = |value: u64| value.checked_ilog10().map_or(1, |log| log as usize + 1);
        match self.n {
            N::PosInt(value) => digits(value),
            N::NegInt(value) => 1 + digits(value.unsigned_abs()),
            N::Float(value) => {
                let mut text = String::new();
                write_finite_f64(&mut text, value);
                text.len()
            }
        }
    }
}

impl From<Num> for Number {
    fn from(value: Num) -> Self {
        match value {
            Num::U64(value) => Self::from(value),
            Num::I64(value) => Self::from(value),
            Num::F64(value) => Self {
                n: N::Float(if value.is_finite() { value } else { 0.0 }),
            },
        }
    }
}

impl From<u64> for Number {
    fn from(value: u64) -> Self {
        Self {
            n: N::PosInt(value),
        }
    }
}

impl From<i64> for Number {
    fn from(value: i64) -> Self {
        Self {
            n: match u64::try_from(value) {
                Ok(value) => N::PosInt(value),
                Err(_) => N::NegInt(value),
            },
        }
    }
}

macro_rules! from_int {
    ($($ty:ty => $wide:ty),*) => {$(
        impl From<$ty> for Number {
            fn from(value: $ty) -> Self {
                Self::from(<$wide>::from(value))
            }
        }
    )*};
}

from_int!(u8 => u64, u16 => u64, u32 => u64, i8 => i64, i16 => i64, i32 => i64);

impl From<usize> for Number {
    fn from(value: usize) -> Self {
        Self::from(value as u64)
    }
}

impl From<isize> for Number {
    fn from(value: isize) -> Self {
        Self::from(value as i64)
    }
}

impl fmt::Display for Number {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = String::new();
        self.write(&mut out);
        formatter.write_str(&out)
    }
}

impl fmt::Debug for Number {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "Number({self})")
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum Num {
    U64(u64),
    I64(i64),
    F64(f64),
}

impl Num {
    pub(crate) const fn unexpected(self) -> crate::error::Unexpected<'static> {
        match self {
            Self::U64(value) => crate::error::Unexpected::Unsigned(value),
            Self::I64(value) => crate::error::Unexpected::Signed(value),
            Self::F64(value) => crate::error::Unexpected::Float(value),
        }
    }
}

#[inline]
fn push_digits(out: &mut String, digits: &[u8]) {
    out.reserve(digits.len());
    for digit in digits {
        out.push(char::from(digit & 0x7F));
    }
}

pub(crate) fn write_u64(out: &mut String, value: u64) {
    let (text, start) = scan::decimal(value);
    let digits = text.get(start..).unwrap_or_default();
    push_digits(out, digits);
}

pub(crate) fn write_i64(out: &mut String, value: i64) {
    if value < 0 {
        out.push('-');
    }
    write_u64(out, value.unsigned_abs());
}

pub(crate) fn write_finite_f64(out: &mut String, value: f64) {
    if value == 0.0 {
        return write_zero(out, value.is_sign_negative());
    }
    match plain_decimal(value.abs()) {
        Some(Plain::Short(digits, places)) => {
            return write_short_plain(out, value < 0.0, digits, places);
        }
        Some(Plain::Long(digits, places)) => {
            return write_long_plain(out, value < 0.0, digits, places);
        }
        None => {}
    }
    let mut text = Scientific::of(format_args!("{value:e}"));
    text.break_tie(value, |text| text.parse() == Ok(value));
    lay_out(out, text.as_str(), -5..=15);
}

const SHORT_DIGITS_BOUND: f64 = 1e15;
const PLAIN_LEAST: f64 = 1e-5;
const MANTISSA_BITS: u32 = f64::MANTISSA_DIGITS - 1;

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_precision_loss,
    reason = "the digits are positive and below `SHORT_DIGITS_BOUND`, which an `f64` holds exactly"
)]
fn plain_decimal(value: f64) -> Option<Plain> {
    if !(PLAIN_LEAST..SHORT_DIGITS_BOUND).contains(&value) {
        return None;
    }
    let twos = i32::try_from(value.to_bits() >> MANTISSA_BITS).ok()? - 1023;
    let places = usize::try_from(14 - ((twos * 1233) >> 12)).ok()?;
    let mut places = places - usize::from(value * POW10.get(places)? >= SHORT_DIGITS_BOUND);
    let power = POW10.get(places)?;
    let mut digits = (value * power + 0.5) as u64;
    #[expect(
        clippy::float_cmp,
        reason = "the decimal must read back as this very value"
    )]
    if digits as f64 / power != value {
        let long = long_decimal(value, places + 1).or_else(|| long_decimal(value, places + 2));
        return long.map(|(digits, places)| Plain::Long(digits, places));
    }
    for (zeros, power) in [(8, 100_000_000), (4, 10_000), (2, 100), (1, 10)] {
        if places >= zeros && digits.is_multiple_of(power) {
            digits /= power;
            places -= zeros;
        }
    }
    Some(Plain::Short(digits, places))
}

enum Plain {
    Short(u64, usize),
    Long(u64, usize),
}

fn long_decimal(value: f64, places: usize) -> Option<(u64, usize)> {
    let bits = value.to_bits();
    let fraction = bits & ((1 << MANTISSA_BITS) - 1);
    if fraction == 0 || places > scan::DECIMAL_MAX {
        return None;
    }
    let mantissa = fraction | 1 << MANTISSA_BITS;
    let five = u128::from(*POW5.get(places)?);
    let down = 1075 - i32::try_from(bits >> MANTISSA_BITS).ok()?;
    let shift = u32::try_from(down + 1 - i32::try_from(places).ok()?).ok()?;
    let scaled = u128::from(mantissa) * 2 * five;
    let digits = nearest_reading_back(scaled, shift, five, mantissa % 2 == 1)?;
    Some((digits, places))
}

#[inline]
fn nearest_reading_back(scaled: u128, shift: u32, five: u128, odd: bool) -> Option<u64> {
    let unit = 1_u128.checked_shl(shift)?;
    let below = scaled >> shift;
    let rest = scaled & (unit - 1);
    let up = rest * 2 > unit || (rest * 2 == unit && below % 2 == 1);
    let distance = if up { unit - rest } else { rest };
    if distance > five || (distance == five && odd) {
        return None;
    }
    u64::try_from(below + u128::from(up)).ok()
}

fn write_long_plain(out: &mut String, negative: bool, digits: u64, places: usize) {
    assert!(
        (1..=PLAIN_PLACES_MAX).contains(&places),
        "a long decimal has one to a few places"
    );
    let (whole, fraction) = match POW10_U64.get(places) {
        Some(scale) => (digits / scale, digits % scale),
        None => (0, digits),
    };
    let mut text = [b'0'; PLAIN_TEXT_MAX];
    put_pairs(&mut text, PLAIN_TEXT_MAX, fraction);
    let point = PLAIN_TEXT_MAX - places - 1;
    put_byte(&mut text, point, b'.');
    let mut start = put_pairs(&mut text, point, whole);
    if negative {
        start -= 1;
        put_byte(&mut text, start, b'-');
    }
    let written = std::str::from_utf8(text.get(start..PLAIN_TEXT_MAX).unwrap_or_default());
    assert!(written.is_ok(), "a plain decimal is ASCII");
    out.push_str(written.unwrap_or_default());
}

const PLAIN_PLACES_MAX: usize = scan::DECIMAL_MAX;
const PLAIN_TEXT_MAX: usize = 32;

fn write_short_plain(out: &mut String, negative: bool, digits: u64, places: usize) {
    if negative {
        out.push('-');
    }
    if places == 0 {
        write_u64(out, digits);
        out.push_str(".0");
        return;
    }
    let (text, start) = scan::decimal(digits);
    assert!(places <= text.len(), "a plain decimal has few places");
    let point = text.len() - places;
    let whole = text.get(start..point).unwrap_or_default();
    if whole.is_empty() {
        out.push('0');
    }
    push_digits(out, whole);
    out.push('.');
    push_digits(out, text.get(point..).unwrap_or_default());
}

#[rustfmt::skip]
const DIGIT_PAIRS: &[u8; 200] = b"\
    0001020304050607080910111213141516171819\
    2021222324252627282930313233343536373839\
    4041424344454647484950515253545556575859\
    6061626364656667686970717273747576777879\
    8081828384858687888990919293949596979899";

#[inline]
#[expect(clippy::cast_possible_truncation, reason = "each pair is below 100")]
fn put_pairs(text: &mut [u8; PLAIN_TEXT_MAX], end: usize, mut value: u64) -> usize {
    let mut start = end;
    // Bound: each pass takes two of the at most twenty digits of a `u64`.
    while value >= 100 {
        start -= 2;
        put_pair(text, start, (value % 100) as usize);
        value /= 100;
    }
    if value >= 10 {
        start -= 2;
        put_pair(text, start, value as usize);
    } else {
        start -= 1;
        put_byte(text, start, b'0' + value as u8);
    }
    start
}

#[inline]
fn put_pair(text: &mut [u8; PLAIN_TEXT_MAX], at: usize, pair: usize) {
    if let (Some(room), Some(pair)) = (
        text.get_mut(at..at + 2),
        DIGIT_PAIRS.get(pair * 2..pair * 2 + 2),
    ) {
        room.copy_from_slice(pair);
    }
}

#[inline]
fn put_byte(text: &mut [u8; PLAIN_TEXT_MAX], at: usize, byte: u8) {
    if let Some(room) = text.get_mut(at) {
        *room = byte;
    }
}

#[rustfmt::skip]
const POW10_U64: [u64; 20] = [
    1, 10, 100, 1_000, 10_000, 100_000, 1_000_000, 10_000_000, 100_000_000, 1_000_000_000, 10_000_000_000, 100_000_000_000, 1_000_000_000_000, 10_000_000_000_000, 100_000_000_000_000, 1_000_000_000_000_000, 10_000_000_000_000_000, 100_000_000_000_000_000, 1_000_000_000_000_000_000, 10_000_000_000_000_000_000,
];

pub(crate) fn write_finite_f32(out: &mut String, value: f32) {
    if value == 0.0 {
        return write_zero(out, value.is_sign_negative());
    }
    let mut text = Scientific::of(format_args!("{value:e}"));
    text.break_tie(f64::from(value), |text| text.parse() == Ok(value));
    lay_out(out, text.as_str(), -6..=12);
}

fn write_zero(out: &mut String, negative: bool) {
    out.push_str(if negative { "-0.0" } else { "0.0" });
}

const SCIENTIFIC_MAX: usize = 24;

struct Scientific {
    text: [u8; SCIENTIFIC_MAX],
    len: usize,
}

impl Scientific {
    fn of(value: fmt::Arguments<'_>) -> Self {
        let mut text = Self {
            text: [0; SCIENTIFIC_MAX],
            len: 0,
        };
        let written = fmt::write(&mut text, value);
        assert!(written.is_ok(), "a float's scientific form is short");
        text
    }

    fn break_tie(&mut self, value: f64, reads_back: impl Fn(&str) -> bool) {
        let Some((digits, exponent)) = self.digits() else {
            return;
        };
        if digits % 2 == 0 || !is_halfway(value, digits, exponent) {
            return;
        }
        let Some(last) = self.as_str().find('e').and_then(|end| end.checked_sub(1)) else {
            return;
        };
        let upper = self.text;
        if let Some(digit) = self.text.get_mut(last) {
            *digit -= 1;
        }
        if !reads_back(self.as_str()) {
            self.text = upper;
        }
    }

    fn digits(&self) -> Option<(u64, i32)> {
        let text = self.as_str();
        let (mantissa, exponent) = text.strip_prefix('-').unwrap_or(text).split_once('e')?;
        let (first, rest) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        let scale = 10_u64.checked_pow(u32::try_from(rest.len()).ok()?)?;
        let rest_value = if rest.is_empty() {
            0
        } else {
            rest.parse().ok()?
        };
        let digits = first.parse::<u64>().ok()?.checked_mul(scale)?;
        let exponent = exponent.parse::<i32>().ok()? - i32::try_from(rest.len()).ok()?;
        Some((digits.checked_add(rest_value)?, exponent))
    }

    fn as_str(&self) -> &str {
        let text = self.text.get(..self.len).unwrap_or_default();
        std::str::from_utf8(text).unwrap_or_default()
    }
}

fn is_halfway(value: f64, digits: u64, exponent: i32) -> bool {
    let bits = value.to_bits();
    let biased = i32::try_from(bits >> MANTISSA_BITS & 0x7FF).unwrap_or_default();
    let fraction = bits & ((1 << MANTISSA_BITS) - 1);
    let (mantissa, power) = if biased == 0 {
        (fraction, -1074)
    } else {
        (fraction | 1 << MANTISSA_BITS, biased - 1075)
    };
    let twos = mantissa.trailing_zeros();
    let power = power + 1 + i32::try_from(twos).unwrap_or_default();
    let fives = 5_u128.checked_pow(exponent.unsigned_abs());
    let (left, right) = (u128::from(mantissa >> twos), u128::from(digits) * 2 - 1);
    let equal = match fives {
        Some(fives) if exponent < 0 => left.checked_mul(fives) == Some(right),
        Some(fives) => right.checked_mul(fives) == Some(left),
        None => false,
    };
    power == exponent && equal
}

impl fmt::Write for Scientific {
    fn write_str(&mut self, part: &str) -> fmt::Result {
        let end = self.len + part.len();
        let room = self.text.get_mut(self.len..end).ok_or(fmt::Error)?;
        room.copy_from_slice(part.as_bytes());
        self.len = end;
        Ok(())
    }
}

fn lay_out(out: &mut String, scientific: &str, plain: std::ops::RangeInclusive<isize>) {
    let (sign, scientific) = match scientific.strip_prefix('-') {
        Some(rest) => ("-", rest),
        None => ("", scientific),
    };
    let (mantissa, exponent) = scientific.split_once('e').unwrap_or((scientific, "0"));
    let exponent: isize = exponent.parse().unwrap_or_default();
    let (first, rest) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let after = isize::try_from(rest.len()).unwrap_or_default();
    out.push_str(sign);
    if !plain.contains(&exponent) {
        out.push_str(first);
        if after > 0 {
            out.push('.');
            out.push_str(rest);
        }
        out.push_str(if exponent >= 0 { "e+" } else { "e-" });
        write_u64(out, exponent.unsigned_abs() as u64);
        return;
    }
    let zeros = |out: &mut String, count: isize| {
        for _ in 0..count {
            out.push('0');
        }
    };
    if exponent < 0 {
        out.push_str("0.");
        zeros(out, -exponent - 1);
        out.push_str(first);
        out.push_str(rest);
    } else if after <= exponent {
        out.push_str(first);
        out.push_str(rest);
        zeros(out, exponent - after);
        out.push_str(".0");
    } else {
        let (whole, fraction) = rest.split_at(exponent.unsigned_abs());
        out.push_str(first);
        out.push_str(whole);
        out.push('.');
        out.push_str(fraction);
    }
}

#[rustfmt::skip]
const POW5: [u64; 28] = [
    1, 5, 25, 125, 625, 3_125, 15_625, 78_125, 390_625, 1_953_125, 9_765_625, 48_828_125, 244_140_625, 1_220_703_125, 6_103_515_625, 30_517_578_125, 152_587_890_625, 762_939_453_125, 3_814_697_265_625, 19_073_486_328_125, 95_367_431_640_625, 476_837_158_203_125, 2_384_185_791_015_625, 11_920_928_955_078_125, 59_604_644_775_390_625, 298_023_223_876_953_125, 1_490_116_119_384_765_625, 7_450_580_596_923_828_125,
];

#[rustfmt::skip]
const POW10: [f64; 309] = [
    1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16,
    1e17, 1e18, 1e19, 1e20, 1e21, 1e22, 1e23, 1e24, 1e25, 1e26, 1e27, 1e28, 1e29, 1e30, 1e31,
    1e32, 1e33, 1e34, 1e35, 1e36, 1e37, 1e38, 1e39, 1e40, 1e41, 1e42, 1e43, 1e44, 1e45, 1e46,
    1e47, 1e48, 1e49, 1e50, 1e51, 1e52, 1e53, 1e54, 1e55, 1e56, 1e57, 1e58, 1e59, 1e60, 1e61,
    1e62, 1e63, 1e64, 1e65, 1e66, 1e67, 1e68, 1e69, 1e70, 1e71, 1e72, 1e73, 1e74, 1e75, 1e76,
    1e77, 1e78, 1e79, 1e80, 1e81, 1e82, 1e83, 1e84, 1e85, 1e86, 1e87, 1e88, 1e89, 1e90, 1e91,
    1e92, 1e93, 1e94, 1e95, 1e96, 1e97, 1e98, 1e99, 1e100, 1e101, 1e102, 1e103, 1e104, 1e105,
    1e106, 1e107, 1e108, 1e109, 1e110, 1e111, 1e112, 1e113, 1e114, 1e115, 1e116, 1e117, 1e118,
    1e119, 1e120, 1e121, 1e122, 1e123, 1e124, 1e125, 1e126, 1e127, 1e128, 1e129, 1e130, 1e131,
    1e132, 1e133, 1e134, 1e135, 1e136, 1e137, 1e138, 1e139, 1e140, 1e141, 1e142, 1e143, 1e144,
    1e145, 1e146, 1e147, 1e148, 1e149, 1e150, 1e151, 1e152, 1e153, 1e154, 1e155, 1e156, 1e157,
    1e158, 1e159, 1e160, 1e161, 1e162, 1e163, 1e164, 1e165, 1e166, 1e167, 1e168, 1e169, 1e170,
    1e171, 1e172, 1e173, 1e174, 1e175, 1e176, 1e177, 1e178, 1e179, 1e180, 1e181, 1e182, 1e183,
    1e184, 1e185, 1e186, 1e187, 1e188, 1e189, 1e190, 1e191, 1e192, 1e193, 1e194, 1e195, 1e196,
    1e197, 1e198, 1e199, 1e200, 1e201, 1e202, 1e203, 1e204, 1e205, 1e206, 1e207, 1e208, 1e209,
    1e210, 1e211, 1e212, 1e213, 1e214, 1e215, 1e216, 1e217, 1e218, 1e219, 1e220, 1e221, 1e222,
    1e223, 1e224, 1e225, 1e226, 1e227, 1e228, 1e229, 1e230, 1e231, 1e232, 1e233, 1e234, 1e235,
    1e236, 1e237, 1e238, 1e239, 1e240, 1e241, 1e242, 1e243, 1e244, 1e245, 1e246, 1e247, 1e248,
    1e249, 1e250, 1e251, 1e252, 1e253, 1e254, 1e255, 1e256, 1e257, 1e258, 1e259, 1e260, 1e261,
    1e262, 1e263, 1e264, 1e265, 1e266, 1e267, 1e268, 1e269, 1e270, 1e271, 1e272, 1e273, 1e274,
    1e275, 1e276, 1e277, 1e278, 1e279, 1e280, 1e281, 1e282, 1e283, 1e284, 1e285, 1e286, 1e287,
    1e288, 1e289, 1e290, 1e291, 1e292, 1e293, 1e294, 1e295, 1e296, 1e297, 1e298, 1e299, 1e300,
    1e301, 1e302, 1e303, 1e304, 1e305, 1e306, 1e307, 1e308
];

#[expect(
    clippy::cast_precision_loss,
    reason = "serde_json values the significand as the nearest f64"
)]
pub(crate) fn f64_from_parts(positive: bool, significand: u64, mut exponent: i32) -> Option<f64> {
    let mut value = significand as f64;
    // Bound: a significand below 2^64 divides to zero within two passes of 1e308, and a
    // non-negative exponent past the table returns.
    loop {
        if let Some(pow) = POW10.get(exponent.unsigned_abs() as usize) {
            if exponent >= 0 {
                value *= pow;
                if value.is_infinite() {
                    return None;
                }
            } else {
                value /= pow;
            }
            break;
        }
        if value == 0.0 {
            break;
        }
        if exponent >= 0 {
            return None;
        }
        value /= 1e308;
        exponent += 308;
    }
    Some(if positive { value } else { -value })
}

#[cfg(kani)]
mod proofs;
