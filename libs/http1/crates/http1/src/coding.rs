use inflate_decoder::{Error as InflateError, Inflate, Status, WINDOW_BYTES, Wrapper};

pub const ACCEPT_ENCODING: &str = "Accept-Encoding";
pub const GZIP: &[u8] = b"gzip";
pub const DECODED_STEP_BYTES_MAX: usize = 32 << 10;
pub const DECODED_PER_WIRE_MAX: u64 = 128;
pub const DECODED_BYTES_FREE: u64 = 1 << 20;
pub const DECODE_PASSES_MAX: u32 = 64;
const ROOM_MIN_BYTES: usize = 4 << 10;
const ROOM_MAX_BYTES: usize = 16 << 10;
const WINDOW_HELD_MAX_BYTES: usize = WINDOW_BYTES + ROOM_MAX_BYTES;
const GZIP_NAMES: [&[u8]; 2] = [b"gzip", b"x-gzip"];

const _: () = assert!(ROOM_MIN_BYTES <= ROOM_MAX_BYTES && ROOM_MAX_BYTES <= DECODED_STEP_BYTES_MAX);
const _: () = assert!(DECODED_STEP_BYTES_MAX as u64 <= DECODED_BYTES_FREE);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodingError {
    Corrupt(InflateError),
    Truncated,
    TooLarge,
}

pub fn offers_gzip<'n>(mut names: impl Iterator<Item = &'n str>) -> bool {
    !names.any(|name| {
        name.eq_ignore_ascii_case("accept-encoding") || name.eq_ignore_ascii_case("range")
    })
}

pub fn is_gzip<'v>(mut values: impl Iterator<Item = &'v [u8]>) -> bool {
    let (Some(value), None) = (values.next(), values.next()) else {
        return false;
    };
    let value = value.trim_ascii();
    GZIP_NAMES
        .iter()
        .any(|name| value.eq_ignore_ascii_case(name))
}

enum Member {
    Between,
    Open(Box<Inflate>),
    Failed(CodingError),
}

#[must_use]
pub struct Gunzip {
    member: Member,
    window: Vec<u8>,
    wire_bytes: u64,
    decoded_bytes: u64,
    decoded_per_wire_max: u64,
}

impl Gunzip {
    pub fn new(decoded_per_wire_max: u64) -> Self {
        Self {
            member: Member::Between,
            window: Vec::new(),
            wire_bytes: 0,
            decoded_bytes: 0,
            decoded_per_wire_max,
        }
    }

    pub fn decoded_bytes(&self) -> u64 {
        self.decoded_bytes
    }

    pub fn decode(&mut self, input: &mut &[u8], out: &mut Vec<u8>) -> Result<(), CodingError> {
        if let Member::Failed(error) = self.member {
            return Err(error);
        }
        let result = self.passes(input, out);
        if let Err(error) = result {
            self.member = Member::Failed(error);
            self.window = Vec::new();
        }
        result
    }

    pub fn finish(&self) -> Result<(), CodingError> {
        match self.member {
            Member::Between => Ok(()),
            Member::Open(_) => Err(CodingError::Truncated),
            Member::Failed(error) => Err(error),
        }
    }

    fn passes(&mut self, input: &mut &[u8], out: &mut Vec<u8>) -> Result<(), CodingError> {
        let (out_before_bytes, mut fresh_from) = (out.len(), self.window.len());
        for _ in 0..DECODE_PASSES_MAX {
            if self.window.len() > WINDOW_BYTES {
                out.reserve_exact(DECODED_STEP_BYTES_MAX - (out.len() - out_before_bytes));
                self.flush(out, fresh_from);
                self.window.drain(..self.window.len() - WINDOW_BYTES);
                fresh_from = self.window.len();
            }
            let held_bytes = self.window.len() - fresh_from;
            let written_bytes = out.len() - out_before_bytes + held_bytes;
            let step_left_bytes = DECODED_STEP_BYTES_MAX - written_bytes;
            if input.is_empty() || step_left_bytes == 0 {
                break;
            }
            let passed = self.pass(input, step_left_bytes);
            if passed != Ok(false) {
                self.flush(out, fresh_from);
                self.window.clear();
                fresh_from = 0;
            }
            passed?;
        }
        self.flush(out, fresh_from);
        assert!(
            out.len() - out_before_bytes <= DECODED_STEP_BYTES_MAX,
            "a step writes at most its bound"
        );
        Ok(())
    }

    fn flush(&self, out: &mut Vec<u8>, fresh_from: usize) {
        let fresh = self.window.get(fresh_from..).unwrap_or_default();
        out.reserve_exact(fresh.len());
        out.extend_from_slice(fresh);
    }

    fn pass(&mut self, input: &mut &[u8], step_left_bytes: usize) -> Result<bool, CodingError> {
        let mut inflate = match core::mem::replace(&mut self.member, Member::Between) {
            Member::Open(inflate) => inflate,
            Member::Between | Member::Failed(_) => Box::new(Inflate::new(Wrapper::Gzip)),
        };
        let room_bytes = step_left_bytes
            .min(ROOM_MAX_BYTES)
            .min(self.window.len().max(ROOM_MIN_BYTES));
        let needed_bytes = self.window.len() + room_bytes;
        if needed_bytes > self.window.capacity() && needed_bytes > ROOM_MAX_BYTES {
            self.window
                .reserve_exact(WINDOW_HELD_MAX_BYTES - self.window.len());
        }
        let (input_before_bytes, window_before_bytes) = (input.len(), self.window.len());
        let status = match inflate.inflate(input, &mut self.window, room_bytes) {
            Ok(status) => status,
            Err(error) => {
                self.window.truncate(window_before_bytes);
                return Err(CodingError::Corrupt(error));
            }
        };
        let fresh_bytes = self.window.len() - window_before_bytes;
        assert!(fresh_bytes <= room_bytes, "a pass writes within its room");
        assert!(
            self.window.len() <= WINDOW_HELD_MAX_BYTES,
            "the window holds its history and one room"
        );
        let ended = status == Status::StreamEnd;
        assert!(
            ended || input.is_empty() || fresh_bytes == room_bytes,
            "a pass that keeps input fills its room"
        );
        if !ended {
            self.member = Member::Open(inflate);
        }
        self.count(input_before_bytes - input.len(), fresh_bytes)?;
        Ok(ended)
    }

    fn count(&mut self, taken_bytes: usize, given_bytes: usize) -> Result<(), CodingError> {
        self.wire_bytes += u64::try_from(taken_bytes).unwrap_or(u64::MAX);
        self.decoded_bytes += u64::try_from(given_bytes).unwrap_or(u64::MAX);
        let allowed_bytes = self
            .wire_bytes
            .saturating_mul(self.decoded_per_wire_max)
            .max(DECODED_BYTES_FREE);
        if self.decoded_bytes > allowed_bytes {
            return Err(CodingError::TooLarge);
        }
        Ok(())
    }
}
