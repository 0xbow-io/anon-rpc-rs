#![no_std]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]
#![deny(unsafe_code)]

#[cfg(feature = "alloc")]
extern crate alloc;

mod kernel;
#[cfg(kani)]
mod proofs;

use core::fmt;

pub use ct_choice::Choice;

use kernel::{
    accepted_value, ct_decode_pairs, ct_encode_pairs, decode_pairs, digit_of, digit_value,
    encode_pairs, first_outside, mask_bytes, outside, scan,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alphabet {
    Either,
    Lower,
}

impl Alphabet {
    #[inline]
    const fn upper_mask(self) -> u16 {
        match self {
            Self::Either => u16::MAX,
            Self::Lower => 0,
        }
    }

    #[inline]
    const fn fold(self) -> u8 {
        match self {
            Self::Either => 0x20,
            Self::Lower => 0,
        }
    }

    #[inline]
    const fn ct_upper_mask(self) -> u32 {
        match self {
            Self::Either => u32::MAX,
            Self::Lower => 0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    Lower,
    Upper,
}

impl Case {
    #[inline]
    const fn is_upper(self) -> bool {
        matches!(self, Self::Upper)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    InvalidDigit { index: usize },
    OddLength,
    Length,
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidDigit { index } => write!(formatter, "invalid hex digit at {index}"),
            Self::OddLength => formatter.write_str("odd number of hex digits"),
            Self::Length => formatter.write_str("hex length does not match the buffer"),
        }
    }
}

impl core::error::Error for Error {}

#[must_use]
#[inline]
pub const fn nibble(digit: u8) -> Option<u8> {
    nibble_in(digit, Alphabet::Either)
}

#[must_use]
#[inline]
pub const fn nibble_in(digit: u8, alphabet: Alphabet) -> Option<u8> {
    let value = digit_value(digit, alphabet.upper_mask());
    if value < 16 {
        Some(value.to_le_bytes()[0])
    } else {
        None
    }
}

#[must_use]
#[inline]
pub const fn digit(nibble: u8, case: Case) -> u8 {
    digit_of((nibble & 0x0f) as u16, case.is_upper())
}

#[must_use]
#[inline]
pub fn is_hex(digits: &[u8], alphabet: Alphabet) -> bool {
    scan(digits, alphabet.fold()) == 0
}

#[inline]
pub fn decode_to_slice(digits: &[u8], out: &mut [u8], alphabet: Alphabet) -> Result<(), Error> {
    check_pairs(digits.len(), out.len())?;
    if decode_pairs(digits, out, alphabet.fold()) == 0 {
        return Ok(());
    }
    out.fill(0);
    Err(first_invalid(digits, alphabet))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_padded_to_slice_spec` proves every index in range"
)]
#[inline]
pub fn decode_padded_to_slice(
    digits: &[u8],
    out: &mut [u8],
    alphabet: Alphabet,
) -> Result<(), Error> {
    if out.len() != digits.len().div_ceil(2) {
        return Err(Error::Length);
    }
    let fold = alphabet.fold();
    let (head, pairs, rest) = if digits.len() % 2 == 1 {
        let (first, pairs) = digits.split_at(1);
        let (lead, rest) = out.split_at_mut(1);
        lead[0] = accepted_value(first[0]);
        (outside(first[0], fold), pairs, rest)
    } else {
        (0, digits, &mut *out)
    };
    if head | decode_pairs(pairs, rest, fold) == 0 {
        return Ok(());
    }
    out.fill(0);
    Err(first_invalid(digits, alphabet))
}

#[inline]
pub fn decode_array<const N: usize>(digits: &[u8], alphabet: Alphabet) -> Result<[u8; N], Error> {
    let mut out = [0u8; N];
    decode_to_slice(digits, &mut out, alphabet)?;
    Ok(out)
}

#[cfg(feature = "alloc")]
#[inline]
pub fn decode(digits: &[u8], alphabet: Alphabet) -> Result<alloc::vec::Vec<u8>, Error> {
    if digits.len() % 2 == 1 {
        return Err(Error::OddLength);
    }
    let mut out = alloc::vec![0u8; digits.len() / 2];
    decode_to_slice(digits, &mut out, alphabet)?;
    Ok(out)
}

#[inline]
pub fn encode_to_str<'out>(
    bytes: &[u8],
    out: &'out mut [u8],
    case: Case,
) -> Result<&'out str, Error> {
    check_digits(bytes.len(), out.len())?;
    encode_pairs(bytes, out, case.is_upper());
    Ok(digits_text(out))
}

#[cfg(feature = "alloc")]
#[must_use]
#[inline]
pub fn encode(bytes: &[u8], case: Case) -> alloc::string::String {
    let mut out = alloc::vec![0u8; 2 * bytes.len()];
    encode_pairs(bytes, &mut out, case.is_upper());
    let text = alloc::string::String::from_utf8(out);
    assert!(text.is_ok(), "every byte written is an ASCII hex digit");
    text.unwrap_or_default()
}

#[inline]
pub fn ct_decode_to_slice(
    digits: &[u8],
    out: &mut [u8],
    alphabet: Alphabet,
) -> Result<Choice, Error> {
    check_pairs(digits.len(), out.len())?;
    let flags = ct_decode_pairs(digits, out, alphabet.ct_upper_mask());
    let refused = flags >> 8;
    mask_bytes(out, refused.wrapping_sub(1));
    Ok(Choice::from_zero(u64::from(refused)))
}

#[inline]
pub fn ct_encode_to_slice(bytes: &[u8], out: &mut [u8], case: Case) -> Result<(), Error> {
    check_digits(bytes.len(), out.len())?;
    ct_encode_pairs(bytes, out, case.is_upper());
    Ok(())
}

#[inline]
pub fn ct_encode_to_str<'out>(
    bytes: &[u8],
    out: &'out mut [u8],
    case: Case,
) -> Result<&'out str, Error> {
    ct_encode_to_slice(bytes, out, case)?;
    Ok(digits_text(out))
}

#[inline]
fn check_pairs(digits: usize, bytes: usize) -> Result<(), Error> {
    if digits % 2 == 1 {
        return Err(Error::OddLength);
    }
    if digits / 2 != bytes {
        return Err(Error::Length);
    }
    Ok(())
}

#[inline]
fn check_digits(bytes: usize, digits: usize) -> Result<(), Error> {
    if digits % 2 == 1 || digits / 2 != bytes {
        return Err(Error::Length);
    }
    Ok(())
}

#[cold]
fn first_invalid(digits: &[u8], alphabet: Alphabet) -> Error {
    let index = first_outside(digits, alphabet.upper_mask());
    assert!(
        index < digits.len(),
        "a refused decode has a byte outside the alphabet"
    );
    Error::InvalidDigit { index }
}

#[inline]
fn digits_text(out: &[u8]) -> &str {
    #[expect(
        unsafe_code,
        reason = "a UTF-8 check would branch on every digit of a secret"
    )]
    // SAFETY: every byte of `out` is one `digit_of` wrote, which is one of `0`-`9`, `a`-`f` or
    // `A`-`F` (`lean/` proves `digit_of` maps each value below 16 into the alphabet), so `out` is
    // ASCII and valid UTF-8.
    unsafe {
        core::str::from_utf8_unchecked(out)
    }
}
