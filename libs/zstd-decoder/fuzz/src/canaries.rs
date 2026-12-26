use zstd_decoder::{Error, canary, decode};

use crate::{CANARIES, CAPACITY, Counts, Input, WINDOW, refused, same, taken_from_refused};

const OUTPUT_BYTE_CHANGED: usize = 0;
const OUTPUT_BYTE_DROPPED: usize = 1;
const OFFSET_ONE_BACK: usize = 2;
const RESERVED_BIT_IGNORED: usize = 3;
const BYTE_UNWRITTEN: usize = 4;

fn canary(counts: &mut Counts, index: usize, armed: bool, fired: bool) {
    if !armed {
        return;
    }
    counts.armed[index] += 1;
    counts.fired[index] += u64::from(fired);
    assert_eq!(
        counts.armed[index], counts.fired[index],
        "canary {} was armed and the comparison passed its bug",
        CANARIES[index]
    );
}

fn planted<T>(bug: u8, run: impl FnOnce() -> T) -> T {
    canary::plant(bug);
    let result = run();
    canary::plant(canary::NONE);
    result
}

pub(crate) fn run(input: &Input<'_>, bytes: &[u8], frame_len: usize, counts: &mut Counts) {
    let frame = input.frame;
    let rest = &frame[frame_len..];
    let len = bytes.len();
    if let Ok((out, after)) = decode(frame, len, WINDOW) {
        let mut changed = out.clone();
        if let Some(byte) = changed.get_mut(len / 2) {
            *byte ^= 0x20;
        }
        canary(
            counts,
            OUTPUT_BYTE_CHANGED,
            len > 0,
            !same(&Ok((changed, after)), bytes, rest),
        );
        let dropped = out[..len.saturating_sub(1)].to_vec();
        canary(
            counts,
            OUTPUT_BYTE_DROPPED,
            len > 0,
            !same(&Ok((dropped, after)), bytes, rest),
        );
    }
    let ours = planted(canary::OFFSET_ONE_BACK, || decode(frame, len, WINDOW));
    let armed = !matches!(&ours, Ok((out, _)) if out == bytes);
    canary(counts, OFFSET_ONE_BACK, armed, !same(&ours, bytes, rest));
    let filled = |fill| {
        canary::set_fill(fill);
        let ours = planted(canary::BYTE_UNWRITTEN, || decode(frame, len, WINDOW));
        canary::set_fill(0);
        ours
    };
    let (zeros, ones) = (filled(0), filled(0xff));
    let armed = !matches!((&zeros, &ones), (Ok((a, _)), Ok((b, _))) if a == b);
    let fired = !same(&zeros, bytes, rest) || !same(&ones, bytes, rest);
    canary(counts, BYTE_UNWRITTEN, armed, fired);
}

pub(crate) fn run_refused(frame: &[u8], counts: &mut Counts) {
    let reserved = frame.get(4).is_some_and(|descriptor| descriptor & 8 != 0);
    if !reserved {
        return;
    }
    let taken = planted(canary::RESERVED_BIT_IGNORED, || taken_from_refused(frame));
    let decodes = planted(canary::RESERVED_BIT_IGNORED, || {
        !refused(&decode(frame, CAPACITY, WINDOW))
            || matches!(
                decode(frame, CAPACITY, WINDOW),
                Err(Error::Shorter { held }) if !refused(&decode(frame, usize::try_from(held).unwrap_or(0), WINDOW))
            )
    });
    canary(counts, RESERVED_BIT_IGNORED, decodes, taken.is_some());
}
