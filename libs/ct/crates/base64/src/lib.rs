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
#[cfg(feature = "alloc")]
mod vartime;

use core::fmt;

#[cfg(feature = "alloc")]
use kernel::PAD;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    InvalidEncoding,
    InvalidLength,
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::InvalidEncoding => {
                "Base64 text doesn't decode: it has a symbol outside the alphabet, \
                 a length no encoding has, padding out of place, or bits set past the last byte; \
                 pass the text exactly as an encoder wrote it"
            }
            Self::InvalidLength => {
                "Base64 output buffer isn't the encoded length; size it to \
                 `text_len(input.len(), alphabet)` bytes"
            }
        })
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alphabet {
    Standard,
    UrlUnpadded,
    StandardUnpadded,
}

impl Alphabet {
    #[must_use]
    #[inline]
    pub const fn symbol_62(self) -> u8 {
        match self {
            Self::Standard | Self::StandardUnpadded => b'+',
            Self::UrlUnpadded => b'-',
        }
    }

    #[must_use]
    #[inline]
    pub const fn symbol_63(self) -> u8 {
        match self {
            Self::Standard | Self::StandardUnpadded => b'/',
            Self::UrlUnpadded => b'_',
        }
    }

    #[must_use]
    #[inline]
    pub const fn padded(self) -> bool {
        match self {
            Self::Standard => true,
            Self::UrlUnpadded | Self::StandardUnpadded => false,
        }
    }
}

#[must_use]
#[inline]
pub const fn text_len(input_len: usize, alphabet: Alphabet) -> usize {
    let blocks = input_len / 3;
    let rest = input_len % 3;
    let last = if rest == 0 {
        0
    } else if alphabet.padded() {
        4
    } else {
        rest + 1
    };
    4 * blocks + last
}

#[inline]
pub fn encode_to_slice(input: &[u8], text: &mut [u8], alphabet: Alphabet) -> Result<(), Error> {
    if text.len() != text_len(input.len(), alphabet) {
        return Err(Error::InvalidLength);
    }
    let (s62, s63) = (alphabet.symbol_62(), alphabet.symbol_63());
    let chunks = input.len() / (3 * kernel::CHUNK_BLOCKS);
    let (whole, rest) = input.split_at(3 * kernel::CHUNK_BLOCKS * chunks);
    let (symbols, tail) = text.split_at_mut(4 * kernel::CHUNK_BLOCKS * chunks);
    kernel::encode_whole(whole, symbols, s62, s63);
    if !rest.is_empty() {
        kernel::encode_last(rest, tail, s62, s63);
    }
    Ok(())
}

#[cfg(feature = "alloc")]
#[must_use]
#[inline]
pub fn encode(input: &[u8], alphabet: Alphabet) -> alloc::string::String {
    let mut text = alloc::vec![0u8; text_len(input.len(), alphabet)];
    let written = encode_to_slice(input, &mut text, alphabet);
    assert!(written.is_ok(), "text sized for the input");
    let text = alloc::string::String::from_utf8(text);
    assert!(text.is_ok(), "every byte written is an ASCII symbol");
    text.unwrap_or_default()
}

#[cfg(feature = "alloc")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `unpadded_spec` proves every index in range"
)]
#[inline]
fn unpadded(text: &[u8], alphabet: Alphabet) -> Result<&[u8], Error> {
    if !alphabet.padded() {
        return Ok(text);
    }
    let len = text.len();
    if 4 * (len / 4) != len {
        return Err(Error::InvalidEncoding);
    }
    let last = len >= 1 && text[len - 1] == PAD;
    let second = len >= 2 && text[len - 2] == PAD;
    if second && !last {
        return Err(Error::InvalidEncoding);
    }
    Ok(&text[..len - usize::from(last) - usize::from(second)])
}

#[cfg(feature = "alloc")]
#[inline]
pub fn decode(text: &[u8], alphabet: Alphabet) -> Result<alloc::vec::Vec<u8>, Error> {
    let symbols = unpadded(text, alphabet)?;
    let chunks = symbols.len() / (4 * kernel::CHUNK_BLOCKS);
    let (whole, last) = symbols.split_at(4 * kernel::CHUNK_BLOCKS * chunks);
    let mut bytes = alloc::vec![0u8; 3 * (symbols.len() / 4) + 3 * (symbols.len() % 4) / 4];
    let (full, tail) = bytes.split_at_mut(3 * kernel::CHUNK_BLOCKS * chunks);
    let (s62, s63) = (alphabet.symbol_62(), alphabet.symbol_63());
    let invalid =
        kernel::decode_whole(whole, full, s62, s63) | kernel::decode_last(last, tail, s62, s63);
    if invalid != 0 {
        return Err(Error::InvalidEncoding);
    }
    Ok(bytes)
}

#[cfg(feature = "alloc")]
#[inline]
pub fn vartime_decode_in_place(
    mut text: alloc::vec::Vec<u8>,
    alphabet: Alphabet,
) -> Result<alloc::vec::Vec<u8>, Error> {
    let table = match alphabet {
        Alphabet::Standard | Alphabet::StandardUnpadded => &vartime::STANDARD,
        Alphabet::UrlUnpadded => &vartime::URL,
    };
    let symbols = unpadded(&text, alphabet)?.len();
    let (blocks, rest) = (symbols / 4, symbols % 4);
    let flags = vartime::decode_blocks(&mut text, blocks, table)
        | vartime::decode_rest(&mut text, blocks, rest, table);
    if flags > 0x3f {
        return Err(Error::InvalidEncoding);
    }
    text.truncate(3 * blocks + 3 * rest / 4);
    Ok(text)
}

#[cfg(feature = "alloc")]
#[inline]
pub fn decode_padding_optional(text: &[u8]) -> Result<alloc::vec::Vec<u8>, Error> {
    let alphabet = if 4 * (text.len() / 4) == text.len() {
        Alphabet::Standard
    } else {
        Alphabet::StandardUnpadded
    };
    decode(text, alphabet)
}

pub trait Encoding {
    const ALPHABET: Alphabet;

    #[cfg(feature = "alloc")]
    #[must_use]
    #[inline]
    fn encode_string(input: &[u8]) -> alloc::string::String {
        encode(input, Self::ALPHABET)
    }

    #[must_use]
    #[inline]
    fn encoded_len(input_len: usize) -> usize {
        text_len(input_len, Self::ALPHABET)
    }

    #[inline]
    fn encode_into(input: &[u8], text: &mut [u8]) {
        let written = encode_to_slice(input, text, Self::ALPHABET);
        assert!(written.is_ok(), "text sized for the input");
    }

    #[cfg(feature = "alloc")]
    #[inline]
    fn decode_vec(input: &str) -> Result<alloc::vec::Vec<u8>, Error> {
        decode(input.as_bytes(), Self::ALPHABET)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Base64;

impl Encoding for Base64 {
    const ALPHABET: Alphabet = Alphabet::Standard;
}

#[derive(Debug, Clone, Copy)]
pub struct Base64UrlUnpadded;

impl Encoding for Base64UrlUnpadded {
    const ALPHABET: Alphabet = Alphabet::UrlUnpadded;
}

#[derive(Debug, Clone, Copy)]
pub struct Base64Unpadded;

impl Encoding for Base64Unpadded {
    const ALPHABET: Alphabet = Alphabet::StandardUnpadded;
}
