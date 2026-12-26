#![no_std]
#![doc = include_str!("../README.md")]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::missing_safety_doc,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::undocumented_unsafe_blocks,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

extern crate alloc;
#[cfg(all(
    feature = "std",
    target_arch = "aarch64",
    not(target_feature = "crc"),
    not(inflate_portable)
))]
extern crate std;

mod adler32;
mod arch;
#[cfg(feature = "fuzz")]
pub mod canary;
#[cfg(not(feature = "fuzz"))]
mod canary;
mod crc32;
mod huffman;
mod inflate;
mod output;

use alloc::vec::Vec;
use core::fmt;

pub use inflate::Inflate;
#[cfg(feature = "fuzz")]
pub use inflate::PAIRS_AFTER_BYTES;

#[cfg(feature = "checksums")]
pub mod checksums {
    pub fn adler32(check: u32, bytes: &[u8]) -> u32 {
        crate::adler32::adler32(check, bytes)
    }

    pub fn adler32_portable(check: u32, bytes: &[u8]) -> u32 {
        crate::adler32::portable(check, bytes)
    }

    pub fn crc32(check: u32, bytes: &[u8]) -> u32 {
        crate::crc32::crc32(check, bytes)
    }

    pub fn crc32_portable(check: u32, bytes: &[u8]) -> u32 {
        !crate::crc32::portable(!check, bytes)
    }
}

pub const WINDOW_BYTES: usize = 32 << 10;
const GROW_MIN_BYTES: usize = 4 << 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wrapper {
    Zlib,
    Gzip,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    StreamEnd,
    Pending,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    HeaderCheck,
    Method,
    WindowSize,
    Dictionary,
    HeaderFlags,
    HeaderCrc,
    BlockType,
    StoredLengths,
    SymbolCounts,
    CodeLengthsSet,
    BitLengthRepeat,
    MissingEndOfBlock,
    LiteralLengthsSet,
    DistancesSet,
    LiteralLengthCode,
    DistanceCode,
    DistanceTooFarBack,
    DataCheck,
    LengthCheck,
    Truncated,
    OutputCap,
}

impl Error {
    pub const ALL: [Error; 21] = [
        Error::HeaderCheck,
        Error::Method,
        Error::WindowSize,
        Error::Dictionary,
        Error::HeaderFlags,
        Error::HeaderCrc,
        Error::BlockType,
        Error::StoredLengths,
        Error::SymbolCounts,
        Error::CodeLengthsSet,
        Error::BitLengthRepeat,
        Error::MissingEndOfBlock,
        Error::LiteralLengthsSet,
        Error::DistancesSet,
        Error::LiteralLengthCode,
        Error::DistanceCode,
        Error::DistanceTooFarBack,
        Error::DataCheck,
        Error::LengthCheck,
        Error::Truncated,
        Error::OutputCap,
    ];

    pub const fn message(self) -> &'static str {
        match self {
            Error::HeaderCheck => "incorrect header check",
            Error::Method => "unknown compression method",
            Error::WindowSize => "invalid window size",
            Error::Dictionary => "Missing dictionary",
            Error::HeaderFlags => "unknown header flags set",
            Error::HeaderCrc => "header crc mismatch",
            Error::BlockType => "invalid block type",
            Error::StoredLengths => "invalid stored block lengths",
            Error::SymbolCounts => "too many length or distance symbols",
            Error::CodeLengthsSet => "invalid code lengths set",
            Error::BitLengthRepeat => "invalid bit length repeat",
            Error::MissingEndOfBlock => "invalid code -- missing end-of-block",
            Error::LiteralLengthsSet => "invalid literal/lengths set",
            Error::DistancesSet => "invalid distances set",
            Error::LiteralLengthCode => "invalid literal/length code",
            Error::DistanceCode => "invalid distance code",
            Error::DistanceTooFarBack => "invalid distance too far back",
            Error::DataCheck => "incorrect data check",
            Error::LengthCheck => "incorrect length check",
            Error::Truncated => "the stream ends before its trailer",
            Error::OutputCap => "the stream decodes to more bytes than the cap",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.message())
    }
}

impl core::error::Error for Error {}

pub fn decompress(
    wrapper: Wrapper,
    input: &[u8],
    cap_bytes: usize,
) -> Result<(Vec<u8>, &[u8]), Error> {
    let mut decoder = Inflate::new(wrapper);
    let mut rest = input;
    let mut out = Vec::new();
    // Bound: each pass that doesn't return fills its room, which is at least the output so far
    // until the output reaches `cap_bytes`; the pass after that has one byte of room and returns.
    loop {
        let room_bytes = if out.len() == cap_bytes {
            1
        } else {
            let grow = out.len().max(GROW_MIN_BYTES);
            (cap_bytes - out.len()).min(grow)
        };
        let before = out.len();
        let status = decoder.inflate(&mut rest, &mut out, room_bytes)?;
        if out.len() > cap_bytes {
            return Err(Error::OutputCap);
        }
        if status == Status::StreamEnd {
            return Ok((out, rest));
        }
        if out.len() < before + room_bytes {
            assert!(
                rest.is_empty(),
                "a pass with room to spare ran out of input"
            );
            return Err(Error::Truncated);
        }
        assert!(
            out.len() <= cap_bytes,
            "a pass filled its room within the cap"
        );
    }
}
