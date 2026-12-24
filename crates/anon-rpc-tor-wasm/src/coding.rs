use alloc::vec::Vec;

use anon_rpc_tor::kind::Kind;
use http1::{CodingError, DECODED_PER_WIRE_MAX, DECODED_STEP_BYTES_MAX, Gunzip};

use crate::http::FetchError;
use crate::route::{HELD_BYTES_MAX, UNREAD_BYTES_MAX};

pub const READ_BATCH_BYTES: u64 = 32 * 1_024;
pub const DECODED_ROOM_BYTES: u64 = UNREAD_BYTES_MAX;
pub const DECODED_HELD_BYTES_MAX: u64 = DECODED_ROOM_BYTES + DECODED_STEP_BYTES_MAX as u64;
pub const ENCODED_HELD_BYTES_MAX: usize = HELD_BYTES_MAX;
pub const GZIP_MEMBER_BYTES_MIN: usize = 18;
const ROOM_UNDER_BATCH_BYTES: u64 = READ_BATCH_BYTES / 2;
// Bound: a step that keeps input either writes a whole `DECODED_STEP_BYTES_MAX`, which room allows at most `DECODED_HELD_BYTES_MAX / DECODED_STEP_BYTES_MAX` times, or ends a member of at least 18 held bytes.
const DECODE_STEPS_MAX: u64 = DECODED_HELD_BYTES_MAX / DECODED_STEP_BYTES_MAX as u64
    + ENCODED_HELD_BYTES_MAX as u64 / GZIP_MEMBER_BYTES_MIN as u64
    + 2;

const _: () = assert!(DECODED_ROOM_BYTES >= READ_BATCH_BYTES);

#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Taken(u64);

impl Taken {
    pub(crate) fn bytes(self) -> u64 {
        self.0
    }
}

pub(crate) struct Decoder {
    gunzip: Gunzip,
    held: Vec<u8>,
    held_at: usize,
    received_bytes: u64,
    taken_bytes: u64,
}

impl Decoder {
    pub(crate) fn new() -> Self {
        let decoded_per_wire_max = if sim_canary!("gzip-bomb-unbounded") {
            u64::MAX
        } else {
            DECODED_PER_WIRE_MAX
        };
        Self {
            gunzip: Gunzip::new(decoded_per_wire_max),
            held: Vec::new(),
            held_at: 0,
            received_bytes: 0,
            taken_bytes: 0,
        }
    }

    #[cfg(feature = "sim")]
    pub(crate) fn held_bytes(&self) -> usize {
        self.held.len() - self.held_at
    }

    pub(crate) fn is_drained(&self) -> bool {
        self.held_at == self.held.len()
    }

    pub(crate) fn push(&mut self, encoded: &[u8]) -> Result<(), FetchError> {
        if self.held_at > 0 {
            self.held.drain(..self.held_at);
            self.held_at = 0;
        }
        if self.held.len() + encoded.len() > ENCODED_HELD_BYTES_MAX {
            return Err(FetchError::Lost(Kind::Internal));
        }
        self.held.extend_from_slice(encoded);
        self.received_bytes += u64::try_from(encoded.len()).unwrap_or(u64::MAX);
        Ok(())
    }

    pub(crate) fn decode(
        &mut self,
        unread_bytes: u64,
        pieces: &mut Vec<Vec<u8>>,
    ) -> Result<Taken, FetchError> {
        let room_bytes = if sim_canary!("wasm-gunzip-room-under-batch") {
            ROOM_UNDER_BATCH_BYTES
        } else {
            DECODED_ROOM_BYTES
        };
        let ignores_room = sim_canary!("wasm-gunzip-ignores-room");
        let (taken_before, mut unread) = (self.taken_bytes, unread_bytes);
        for _ in 0..DECODE_STEPS_MAX {
            if self.is_drained() || (unread > room_bytes && !ignores_room) {
                assert!(
                    ignores_room || unread <= unread_bytes.max(DECODED_HELD_BYTES_MAX),
                    "a decoder holds at most its room and one step decoded"
                );
                return Ok(Taken(self.taken_bytes - taken_before));
            }
            let mut input = self.held.get(self.held_at..).unwrap_or_default();
            let before = input.len();
            let mut piece = Vec::new();
            self.gunzip
                .decode(&mut input, &mut piece)
                .map_err(FetchError::Gunzip)?;
            let taken = before - input.len();
            self.held_at += taken;
            self.taken_bytes += u64::try_from(taken).unwrap_or(u64::MAX);
            assert!(
                self.taken_bytes <= self.received_bytes,
                "a decoder takes only bytes it was given"
            );
            unread += u64::try_from(piece.len()).unwrap_or(u64::MAX);
            if !piece.is_empty() {
                pieces.push(piece);
            }
        }
        Err(FetchError::ResponseTooLarge)
    }

    pub(crate) fn finish(&self) -> Result<(), FetchError> {
        match self.gunzip.finish() {
            Err(CodingError::Truncated) if sim_canary!("gzip-truncated-ends-clean") => Ok(()),
            Err(error) => Err(FetchError::Gunzip(error)),
            Ok(()) => Ok(()),
        }
    }
}
