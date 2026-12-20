use core::{cmp::Ordering, fmt};

const LIMBS: usize = 4;
const DECIMAL_CHUNK: u64 = 10_000_000_000_000_000_000;
const DECIMAL_CHUNK_DIGITS: usize = 19;
const DECIMAL_CHUNKS_MAX: usize = 5;
const DECIMAL_DIGITS_MAX: usize = DECIMAL_CHUNK_DIGITS * DECIMAL_CHUNKS_MAX;

const _: () = assert!(DECIMAL_CHUNK == 10_u64.pow(19));
const _: () = assert!(DECIMAL_DIGITS_MAX >= 78);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct U256([u64; LIMBS]);

impl U256 {
    pub const ZERO: U256 = U256([0; LIMBS]);

    pub fn from_u128(value: u128) -> U256 {
        U256([
            low_u64(value & u128::from(u64::MAX)),
            low_u64(value >> 64),
            0,
            0,
        ])
    }

    pub fn from_be_bytes(bytes: &[u8; 32]) -> U256 {
        let mut limbs = [0_u64; LIMBS];
        for (limb, chunk) in limbs.iter_mut().zip(bytes.rchunks_exact(8)) {
            let mut word = [0_u8; 8];
            word.copy_from_slice(chunk);
            *limb = u64::from_be_bytes(word);
        }
        U256(limbs)
    }

    pub fn to_be_bytes(&self) -> [u8; 32] {
        let mut out = [0_u8; 32];
        for (chunk, limb) in out.rchunks_exact_mut(8).zip(self.0) {
            chunk.copy_from_slice(&limb.to_be_bytes());
        }
        out
    }

    pub fn product(a: u64, b: u128) -> U256 {
        let a = u128::from(a);
        let b_lo = b & u128::from(u64::MAX);
        let b_hi = b >> 64;
        let lo = a * b_lo;
        let hi = a * b_hi + (lo >> 64);
        U256::from_limbs_of(lo, hi)
    }

    fn from_limbs_of(lo: u128, hi: u128) -> U256 {
        let mask = u128::from(u64::MAX);
        U256([low_u64(lo & mask), low_u64(hi & mask), low_u64(hi >> 64), 0])
    }

    pub fn to_u128(&self) -> Option<u128> {
        if self.0[2] != 0 || self.0[3] != 0 {
            return None;
        }
        Some(u128::from(self.0[0]) | (u128::from(self.0[1]) << 64))
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.0[1] != 0 || self.0[2] != 0 || self.0[3] != 0 {
            return None;
        }
        Some(self.0[0])
    }

    fn is_zero(&self) -> bool {
        self.0 == [0; LIMBS]
    }

    pub(crate) fn mul_add_small(&mut self, factor: u64, addend: u64) -> bool {
        let mut carry = u128::from(addend);
        for limb in &mut self.0 {
            let wide = u128::from(*limb) * u128::from(factor) + carry;
            *limb = low_u64(wide & u128::from(u64::MAX));
            carry = wide >> 64;
        }
        carry == 0
    }

    fn div_rem_small(&mut self, divisor: u64) -> u64 {
        assert!(divisor != 0, "a decimal chunk divides");
        let mut remainder = 0_u128;
        for limb in self.0.iter_mut().rev() {
            let wide = (remainder << 64) | u128::from(*limb);
            *limb = low_u64(wide / u128::from(divisor));
            remainder = wide % u128::from(divisor);
        }
        low_u64(remainder)
    }

    pub fn write_decimal(&self, out: &mut String) {
        let mut chunks = [0_u64; DECIMAL_CHUNKS_MAX];
        let mut value = *self;
        let mut used = 0;
        for chunk in &mut chunks {
            *chunk = value.div_rem_small(DECIMAL_CHUNK);
            used += 1;
            if value.is_zero() {
                break;
            }
        }
        assert!(value.is_zero(), "five chunks hold 2^256");
        let mut first = true;
        for chunk in chunks.get(..used).unwrap_or_default().iter().rev() {
            push_chunk(out, *chunk, first);
            first = false;
        }
    }
}

fn low_u64(value: u128) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

fn push_chunk(out: &mut String, chunk: u64, first: bool) {
    let mut digits = [b'0'; DECIMAL_CHUNK_DIGITS];
    let mut rest = chunk;
    let mut start = DECIMAL_CHUNK_DIGITS;
    for slot in digits.iter_mut().rev() {
        *slot = b'0' + u8::try_from(rest % 10).unwrap_or(0);
        rest /= 10;
        start -= 1;
        if rest == 0 && first {
            break;
        }
    }
    let shown = digits.get(start..).unwrap_or_default();
    out.push_str(core::str::from_utf8(shown).unwrap_or_default());
}

impl Ord for U256 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.iter().rev().cmp(other.0.iter().rev())
    }
}

impl PartialOrd for U256 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for U256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut text = String::with_capacity(DECIMAL_DIGITS_MAX);
        self.write_decimal(&mut text);
        f.write_str(&text)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuantityError {
    Digit,
    Overflow,
}

pub fn parse_quantity(text: &str) -> Result<U256, QuantityError> {
    let bytes = text.as_bytes();
    let (radix, digits) = match bytes {
        [b'0', b'x' | b'X', rest @ ..] => (16, rest),
        [b'0', b'o' | b'O', rest @ ..] => (8, rest),
        [b'0', b'b' | b'B', rest @ ..] => (2, rest),
        _ => (10, bytes),
    };
    let mut value = U256::ZERO;
    for &byte in digits {
        let digit = match byte {
            b'0'..=b'9' => byte - b'0',
            b'a'..=b'z' => byte - b'a' + 10,
            b'A'..=b'Z' => byte - b'A' + 10,
            b'_' => continue,
            _ => return Err(QuantityError::Digit),
        };
        if u64::from(digit) >= radix {
            return Err(QuantityError::Digit);
        }
        if !value.mul_add_small(radix, u64::from(digit)) {
            return Err(QuantityError::Overflow);
        }
    }
    Ok(value)
}
