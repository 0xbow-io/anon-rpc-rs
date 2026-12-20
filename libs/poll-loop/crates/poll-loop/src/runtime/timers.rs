use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::task::{Context, Waker};

use super::shared::Locked;
use crate::bounds::TIMERS_MAX;
use crate::seam::{Bound, NetError};

const HEAP_SLACK: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct TimerKey {
    slot: u32,
    generation: u64,
}

struct Slot {
    generation: u64,
    live: bool,
    fired: bool,
    waker: Option<Waker>,
}

#[derive(Default)]
struct Slab {
    slots: Vec<Slot>,
    free: Vec<u32>,
    armed: Vec<(u64, TimerKey)>,
}

impl Slab {
    fn grow(&mut self) -> Option<u32> {
        let index = u32::try_from(self.slots.len()).ok()?;
        if index >= TIMERS_MAX {
            return None;
        }
        self.slots.push(Slot {
            generation: 0,
            live: false,
            fired: false,
            waker: None,
        });
        Some(index)
    }

    fn get(&mut self, key: TimerKey) -> Option<&mut Slot> {
        let slot = self.slots.get_mut(usize::try_from(key.slot).ok()?)?;
        (slot.live && slot.generation == key.generation).then_some(slot)
    }
}

fn live(slots: &[Slot], key: TimerKey) -> bool {
    usize::try_from(key.slot)
        .ok()
        .and_then(|index| slots.get(index))
        .is_some_and(|slot| slot.live && slot.generation == key.generation)
}

impl Slab {}

pub(crate) struct Timers(Locked<Slab>);

impl Timers {
    pub(crate) fn new() -> Self {
        Self(Locked::new(Slab::default()))
    }

    pub(crate) fn claim(
        &self,
        deadline_ms: u64,
        context: &Context<'_>,
    ) -> Result<TimerKey, NetError> {
        self.0.with(|slab| {
            let index = slab.free.pop().or_else(|| slab.grow());
            let slot = index.and_then(|index| slab.slots.get_mut(usize::try_from(index).ok()?));
            let (Some(index), Some(slot)) = (index, slot) else {
                return Err(NetError::Full(Bound::Timers));
            };
            assert!(!slot.live, "a free slot is not live");
            slot.live = true;
            slot.fired = false;
            slot.waker = Some(context.waker().clone());
            let key = TimerKey {
                slot: index,
                generation: slot.generation,
            };
            if slab.armed.len() >= usize::try_from(TIMERS_MAX).unwrap_or(usize::MAX) {
                let slots = &slab.slots;
                slab.armed.retain(|(_, key)| live(slots, *key));
            }
            slab.armed.push((deadline_ms, key));
            assert!(
                slab.armed.len() <= usize::try_from(TIMERS_MAX).unwrap_or(usize::MAX),
                "every armed entry names a live slot"
            );
            Ok(key)
        })
    }

    pub(crate) fn wait(&self, key: TimerKey, context: &Context<'_>) -> bool {
        self.0.with(|slab| {
            let Some(slot) = slab.get(key) else {
                return true;
            };
            if !slot.fired {
                match &mut slot.waker {
                    Some(kept) => kept.clone_from(context.waker()),
                    None => slot.waker = Some(context.waker().clone()),
                }
            }
            slot.fired
        })
    }

    pub(crate) fn release(&self, key: TimerKey) {
        let waker = self.0.with(|slab| {
            let slot = slab.get(key)?;
            assert!(slot.generation < u64::MAX, "a generation never wraps");
            slot.generation += 1;
            slot.live = false;
            let waker = slot.waker.take();
            slab.free.push(key.slot);
            waker
        });
        drop(waker);
    }

    pub(crate) fn fire(&self, keys: impl IntoIterator<Item = TimerKey>, wakers: &mut Vec<Waker>) {
        self.0.with(|slab| {
            for key in keys {
                if let Some(slot) = slab.get(key) {
                    slot.fired = true;
                    wakers.extend(slot.waker.take());
                }
            }
        });
    }

    pub(crate) fn move_armed(&self, heap: &mut BinaryHeap<Reverse<(u64, TimerKey)>>) {
        let max = usize::try_from(TIMERS_MAX).unwrap_or(usize::MAX);
        self.0.with(|slab| {
            let live_count = slab.slots.len() - slab.free.len();
            for (deadline_ms, key) in slab.armed.drain(..) {
                if heap.len() >= max || heap.len() >= HEAP_SLACK.max(2 * live_count) {
                    heap.retain(|Reverse((_, kept))| live(&slab.slots, *kept));
                }
                assert!(heap.len() < max, "every live timer holds a slot");
                heap.push(Reverse((deadline_ms, key)));
            }
        });
    }

    pub(crate) fn drop_released(&self, heap: &mut BinaryHeap<Reverse<(u64, TimerKey)>>) {
        self.0.with(|slab| {
            // Bound: pops each entry at most once, and TIMERS_MAX bounds the heap.
            for _ in 0..heap.len() {
                match heap.peek() {
                    Some(Reverse((_, key))) if !live(&slab.slots, *key) => {
                        heap.pop();
                    }
                    _ => return,
                }
            }
        });
    }

    pub(crate) fn wake_all(&self, wakers: &mut Vec<Waker>) {
        self.0.with(|slab| {
            for slot in &mut slab.slots {
                wakers.extend(slot.waker.take());
            }
        });
    }
}
