#![cfg_attr(
    not(loom),
    expect(
        clippy::disallowed_types,
        reason = "sleeps claim timer slots on any thread and the loop checks them; the claim bits and each slot's generation are single words"
    )
)]

use core::ptr;
#[cfg(not(loom))]
use core::sync::atomic::{AtomicPtr, AtomicU64, Ordering};
#[cfg(loom)]
use loom::sync::atomic::{AtomicPtr, AtomicU64, Ordering};

use crate::bounds::TIMERS_MAX;

const CHUNK_SLOTS: usize = u64::BITS as usize;
const CLAIM_WORDS: usize = TIMERS_MAX.div_ceil(u64::BITS) as usize;
pub(crate) const CLAIM_TRIES_MAX: u32 = 2 * TIMERS_MAX;

const _: () = assert!(TIMERS_MAX.is_multiple_of(u64::BITS));

type Chunk = [AtomicU64; CHUNK_SLOTS];

pub(crate) struct Claims {
    used: [AtomicU64; CLAIM_WORDS],
    chunks: [AtomicPtr<Chunk>; CLAIM_WORDS],
}

impl Claims {
    pub(crate) fn new() -> Self {
        Self {
            used: core::array::from_fn(|_| AtomicU64::new(0)),
            chunks: core::array::from_fn(|_| AtomicPtr::new(ptr::null_mut())),
        }
    }

    pub(crate) fn claim(&self) -> Option<(u32, u64)> {
        let mut index = 0_usize;
        // Bound: CLAIM_TRIES_MAX tries; a full word moves to the next, and the last full word ends the scan.
        for _ in 0..CLAIM_TRIES_MAX {
            let word = self.used.get(index)?;
            let bits = word.load(Ordering::SeqCst);
            if bits == u64::MAX {
                index += 1;
                continue;
            }
            let bit = (!bits).trailing_zeros();
            if word.fetch_or(1 << bit, Ordering::SeqCst) & (1 << bit) != 0 {
                continue;
            }
            let slot = u32::try_from(index).ok()? * u64::BITS + bit;
            let generation = self.installed(index)?.get(bit as usize)?;
            return Some((slot, generation.load(Ordering::SeqCst)));
        }
        None
    }

    fn installed(&self, index: usize) -> Option<&Chunk> {
        if let Some(chunk) = self.chunk(index) {
            return Some(chunk);
        }
        self.chunks.get(index).map(install)
    }

    fn chunk(&self, index: usize) -> Option<&Chunk> {
        let chunk = self.chunks.get(index)?.load(Ordering::SeqCst);
        // SAFETY: a non-null pointer in `chunks` came from `Box::into_raw` in `install` and
        // stays there until `Claims` drops, which outlives this borrow.
        (!chunk.is_null()).then(|| unsafe { &*chunk })
    }

    fn generation(&self, slot: u32) -> Option<&AtomicU64> {
        let index = usize::try_from(slot / u64::BITS).ok()?;
        let offset = usize::try_from(slot % u64::BITS).ok()?;
        self.chunk(index)?.get(offset)
    }

    pub(crate) fn release(&self, slot: u32, generation: u64) {
        let Some(kept) = self.generation(slot) else {
            return;
        };
        let before = kept.fetch_add(1, Ordering::SeqCst);
        assert_eq!(before, generation, "a claim is released once");
        assert!(before < u64::MAX, "a generation never wraps");
        let index = usize::try_from(slot / u64::BITS).unwrap_or(usize::MAX);
        let bit = 1_u64 << (slot % u64::BITS);
        let held = self
            .used
            .get(index)
            .map_or(0, |word| word.fetch_and(!bit, Ordering::SeqCst));
        assert!(held & bit != 0, "a released claim was held");
    }

    pub(crate) fn live(&self, slot: u32, generation: u64) -> bool {
        self.generation(slot)
            .is_some_and(|kept| kept.load(Ordering::SeqCst) == generation)
    }

    pub(crate) fn live_count(&self) -> u32 {
        self.used
            .iter()
            .map(|word| word.load(Ordering::Relaxed).count_ones())
            .sum()
    }
}

#[cold]
fn install(kept: &AtomicPtr<Chunk>) -> &Chunk {
    let fresh = Box::into_raw(Box::new(core::array::from_fn(|_| AtomicU64::new(0))));
    let installed = if loom_canary!("claims-install-overwrites") {
        kept.store(fresh, Ordering::SeqCst);
        fresh
    } else {
        match kept.compare_exchange(ptr::null_mut(), fresh, Ordering::SeqCst, Ordering::SeqCst) {
            Ok(_) => fresh,
            Err(installed) => {
                // SAFETY: `fresh` came from `Box::into_raw` above, and the failed exchange left it
                // unpublished.
                drop(unsafe { Box::from_raw(fresh) });
                installed
            }
        }
    };
    // SAFETY: `installed` came from `Box::into_raw`, sits in `kept`, one of the chunks of a
    // `Claims`, and stays there until that `Claims` drops, which outlives this borrow.
    unsafe { &*installed }
}

impl Drop for Claims {
    fn drop(&mut self) {
        for kept in &self.chunks {
            let chunk = kept.swap(ptr::null_mut(), Ordering::SeqCst);
            if !chunk.is_null() {
                // SAFETY: a non-null pointer in `chunks` came from `Box::into_raw` in `install`,
                // and `drop` holds `Claims` alone.
                drop(unsafe { Box::from_raw(chunk) });
            }
        }
    }
}
