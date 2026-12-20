#![expect(
    unsafe_code,
    reason = "an idle connection moves between threads through an atomic pointer slot, which takes fewer instructions per request than a locked list at 8 and 64 callers on the direct bench; each block turns a pointer this module made back into its one box"
)]
#![expect(
    clippy::disallowed_types,
    reason = "the shelf hands one idle connection to one caller with a swap, so each slot owns its connection alone and the closed flag only refuses later puts"
)]

use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

use crate::client::Conn;

pub(crate) const SHELF_MAX: usize = 64;

const _: fn() = || {
    fn moves_between_threads<T: Send>() {}
    moves_between_threads::<Conn>();
};

pub(crate) enum Fit {
    Take,
    Keep,
    Drop,
}

pub(crate) struct Shelf {
    slots: [AtomicPtr<Conn>; SHELF_MAX],
    closed: AtomicBool,
}

impl Shelf {
    pub(crate) fn new() -> Shelf {
        Shelf {
            slots: std::array::from_fn(|_| AtomicPtr::new(ptr::null_mut())),
            closed: AtomicBool::new(false),
        }
    }

    pub(crate) fn put(&self, conn: Box<Conn>) {
        if self.closed.load(Ordering::SeqCst) {
            return;
        }
        let raw = Box::into_raw(conn);
        for slot in &self.slots {
            let placed =
                slot.compare_exchange(ptr::null_mut(), raw, Ordering::SeqCst, Ordering::Relaxed);
            if placed.is_err() {
                continue;
            }
            if self.closed.load(Ordering::SeqCst) {
                let back = slot.compare_exchange(
                    raw,
                    ptr::null_mut(),
                    Ordering::SeqCst,
                    Ordering::Relaxed,
                );
                if back.is_ok() {
                    // SAFETY: `raw` came from `Box::into_raw` above, and the exchange took it out of
                    // the slot, so this call holds the only pointer to it.
                    drop(unsafe { Box::from_raw(raw) });
                }
            }
            return;
        }
        // SAFETY: `raw` came from `Box::into_raw` above and no slot took it.
        drop(unsafe { Box::from_raw(raw) });
    }

    pub(crate) fn take(&self, mut fit: impl FnMut(&mut Conn) -> Fit) -> Option<Box<Conn>> {
        for slot in &self.slots {
            if slot.load(Ordering::Relaxed).is_null() {
                continue;
            }
            let Some(mut conn) = claim(slot) else {
                continue;
            };
            match fit(&mut conn) {
                Fit::Take => return Some(conn),
                Fit::Keep => self.put(conn),
                Fit::Drop => drop(conn),
            }
        }
        None
    }

    pub(crate) fn retain(&self, mut keep: impl FnMut(&Conn) -> bool) {
        for slot in &self.slots {
            if let Some(conn) = claim(slot)
                && keep(&conn)
            {
                self.put(conn);
            }
        }
    }

    pub(crate) fn is_closed(&self) -> bool {
        self.closed.load(Ordering::SeqCst)
    }

    pub(crate) fn close(&self) {
        self.closed.store(true, Ordering::SeqCst);
        for slot in &self.slots {
            drop(claim(slot));
        }
    }
}

fn claim(slot: &AtomicPtr<Conn>) -> Option<Box<Conn>> {
    let raw = slot.swap(ptr::null_mut(), Ordering::SeqCst);
    if raw.is_null() {
        return None;
    }
    // SAFETY: every non-null pointer in a slot came from `Box::into_raw` in `put`, and the swap
    // took it out of the slot, so this call holds the only pointer to it.
    Some(unsafe { Box::from_raw(raw) })
}

impl Drop for Shelf {
    fn drop(&mut self) {
        self.close();
    }
}
