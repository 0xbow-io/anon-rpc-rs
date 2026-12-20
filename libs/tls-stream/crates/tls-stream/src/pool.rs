#![expect(
    clippy::disallowed_types,
    reason = "a handshake draws its random bytes from one read of the seam's entropy; the session alone takes from the pool, each byte leaves once and is zeroed, and the shared borrow the TLS client holds needs the pool to be Sync"
)]

use core::sync::atomic::{AtomicU8, AtomicUsize, Ordering};

use poll_loop::Net;

use crate::bounds::ENTROPY_POOL_BYTES;

pub(crate) struct Pool {
    bytes: [AtomicU8; ENTROPY_POOL_BYTES],
    taken: AtomicUsize,
}

impl Pool {
    pub(crate) fn filled(net: &dyn Net) -> Pool {
        let mut fresh = [0_u8; ENTROPY_POOL_BYTES];
        let taken = if net.fill_entropy(&mut fresh).is_ok() {
            0
        } else {
            ENTROPY_POOL_BYTES
        };
        let pool = Pool {
            bytes: fresh.map(AtomicU8::new),
            taken: AtomicUsize::new(taken),
        };
        fresh.fill(0);
        core::hint::black_box(&fresh);
        pool
    }

    pub(crate) fn take(&self, out: &mut [u8]) -> bool {
        let wanted = out.len();
        let start = self.taken.load(Ordering::Relaxed);
        let Some(end) = start
            .checked_add(wanted)
            .filter(|end| *end <= ENTROPY_POOL_BYTES)
        else {
            return false;
        };
        self.taken.store(end, Ordering::Relaxed);
        let Some(slots) = self.bytes.get(start..end) else {
            return false;
        };
        // Bound: one pass per byte asked for, at most ENTROPY_POOL_BYTES.
        for (slot, byte) in slots.iter().zip(out.iter_mut()) {
            *byte = slot.swap(0, Ordering::Relaxed);
        }
        true
    }
}
