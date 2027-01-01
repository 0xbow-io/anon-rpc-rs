use alloc::collections::VecDeque;
use alloc::vec::Vec;

use super::{HELD_MAX, INBOX_MAX};

pub(super) fn place(
    delivered: &mut u64,
    inbox: &mut VecDeque<u8>,
    held: &mut Vec<(u64, Vec<u8>)>,
    offset: u64,
    data: &[u8],
) {
    if data.is_empty() {
        return;
    }
    if offset > *delivered {
        if !holds(held, offset) && held.len() < HELD_MAX {
            held.push((offset, data.to_vec()));
        }
        return;
    }
    accept(delivered, inbox, offset, data);
    let mut at = 0;
    // Bound: a turn passes one held part or removes one and starts over, so at most
    // `HELD_MAX` removals of `HELD_MAX` passes each.
    while at < held.len() {
        let mut ready = false;
        if let Some((start, _)) = held.get(at) {
            ready = *start <= *delivered;
        }
        if ready {
            let (start, part) = held.swap_remove(at);
            accept(delivered, inbox, start, &part);
            at = 0;
        } else {
            at += 1;
        }
    }
}

fn holds(held: &[(u64, Vec<u8>)], offset: u64) -> bool {
    let mut at = 0;
    // Bound: one turn for each of at most `HELD_MAX` held parts.
    while at < held.len() {
        if let Some((start, _)) = held.get(at)
            && *start == offset
        {
            return true;
        }
        at += 1;
    }
    false
}

fn accept(delivered: &mut u64, inbox: &mut VecDeque<u8>, offset: u64, data: &[u8]) {
    let end = offset.saturating_add(data.len() as u64);
    if end <= *delivered || sim_canary!("tunnel-skips-offsets") {
        if sim_canary!("tunnel-skips-offsets") {
            append(inbox, data);
            *delivered = (*delivered).max(end);
        }
        return;
    }
    let skip = usize::try_from(*delivered - offset).unwrap_or(usize::MAX);
    let fresh = data.get(skip..).unwrap_or(&[]);
    let room = INBOX_MAX.saturating_sub(inbox.len());
    let take = fresh.len().min(room);
    append(inbox, fresh.get(..take).unwrap_or(&[]));
    *delivered += take as u64;
}

fn append(inbox: &mut VecDeque<u8>, bytes: &[u8]) {
    inbox.extend(bytes.iter().copied());
}
