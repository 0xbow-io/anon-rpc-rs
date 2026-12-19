use crate::{BITS_LEFT, Error, PAST_START};
use std::mem::MaybeUninit;
#[expect(
    clippy::disallowed_types,
    reason = "a plant reaches every decode of a fuzz build"
)]
use std::sync::atomic::{AtomicU8, Ordering};

pub const NONE: u8 = 0;
pub const OFFSET_ONE_BACK: u8 = 1;
pub const RESERVED_BIT_IGNORED: u8 = 2;
pub const BYTE_UNWRITTEN: u8 = 3;

#[expect(
    clippy::disallowed_types,
    reason = "a plant reaches every decode of a fuzz build"
)]
static PLANTED: AtomicU8 = AtomicU8::new(NONE);
#[expect(
    clippy::disallowed_types,
    reason = "a plant reaches every decode of a fuzz build"
)]
static FILL: AtomicU8 = AtomicU8::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a plant reaches every decode of a fuzz build"
)]
static LENIENT: AtomicU8 = AtomicU8::new(STRICT);

pub fn plant(bug: u8) {
    PLANTED.store(bug, Ordering::Relaxed);
}

pub fn set_fill(byte: u8) {
    FILL.store(byte, Ordering::Relaxed);
}

fn planted(bug: u8) -> bool {
    PLANTED.load(Ordering::Relaxed) == bug
}

pub(crate) fn reserved_bit(descriptor: u8) -> u8 {
    if planted(RESERVED_BIT_IGNORED) {
        descriptor & !8
    } else {
        descriptor
    }
}

pub(crate) fn offset(back: usize) -> usize {
    back + usize::from(planted(OFFSET_ONE_BACK))
}

#[expect(
    clippy::indexing_slicing,
    reason = "`written` is at most the length of both, which are as long"
)]
pub(crate) fn unwritten<'t, 'f>(
    to: &'t mut [MaybeUninit<u8>],
    from: &'f [u8],
) -> (&'t mut [MaybeUninit<u8>], &'f [u8]) {
    let written = from.len() - usize::from(planted(BYTE_UNWRITTEN) && !from.is_empty());
    (&mut to[..written], &from[..written])
}

pub(crate) fn fill(out: &mut Vec<u8>) {
    let byte = FILL.load(Ordering::Relaxed);
    out.spare_capacity_mut().fill(MaybeUninit::new(byte));
}

pub(crate) fn fill_held(held: &mut [MaybeUninit<u8>]) {
    held.fill(MaybeUninit::new(FILL.load(Ordering::Relaxed)));
}

pub const STRICT: u8 = 0;
pub const BITS_LEFT_ACCEPTED: u8 = 1;
pub const PAST_START_ACCEPTED: u8 = 2;

pub const UNMARKED_ACCEPTED: u8 = 3;

pub fn set_lenient(lenient: u8) {
    LENIENT.store(lenient, Ordering::Relaxed);
}

pub(crate) fn unmarked_accepted() -> bool {
    LENIENT.load(Ordering::Relaxed) >= UNMARKED_ACCEPTED
}

pub(crate) fn four_stream_end(error: Error) -> Result<(), Error> {
    let lenient = LENIENT.load(Ordering::Relaxed);
    match error {
        Error::Invalid(BITS_LEFT) if lenient >= BITS_LEFT_ACCEPTED => Ok(()),
        Error::Invalid(PAST_START) if lenient >= PAST_START_ACCEPTED => Ok(()),
        error => Err(error),
    }
}
