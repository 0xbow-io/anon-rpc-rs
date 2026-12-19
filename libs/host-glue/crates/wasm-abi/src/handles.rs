use std::cell::RefCell;
use std::thread::LocalKey;

use crate::Thrown;

const INDEX_BITS: u32 = 20;
const INDEX_MASK: u32 = (1 << INDEX_BITS) - 1;
const GENERATION_MASK: u32 = u32::MAX >> INDEX_BITS;

pub const MAX_HANDLES: usize = INDEX_MASK as usize - 1;

#[cfg(not(kani))]
pub(crate) const CAPACITY: usize = MAX_HANDLES;
#[cfg(kani)]
pub(crate) const CAPACITY: usize = 3;

pub struct Handles<T> {
    name: &'static str,
    slots: RefCell<Slots<T>>,
}

struct Slots<T> {
    entries: Vec<Entry<T>>,
    free: Vec<usize>,
}

struct Entry<T> {
    generation: u32,
    value: Option<T>,
}

impl<T> Handles<T> {
    pub const fn new(name: &'static str) -> Self {
        Self {
            name,
            slots: RefCell::new(Slots {
                entries: Vec::new(),
                free: Vec::new(),
            }),
        }
    }

    pub fn insert(&self, value: T) -> Result<u32, Thrown> {
        let mut slots = self.slots.borrow_mut();
        let index = match slots.free.pop() {
            Some(index) => index,
            None if slots.entries.len() < CAPACITY => {
                slots.entries.push(Entry {
                    generation: 0,
                    value: None,
                });
                assert!(
                    slots.entries.len() <= CAPACITY,
                    "a table holds at most its capacity"
                );
                slots.entries.len() - 1
            }
            None => {
                return Err(Thrown::plain(format!(
                    "wasm-abi: more than {MAX_HANDLES} {} values are live",
                    self.name
                )));
            }
        };
        let entry = slots
            .entries
            .get_mut(index)
            .ok_or_else(|| Thrown::plain("wasm-abi: a free slot is out of range"))?;
        entry.value = Some(value);
        let generation = entry.generation;
        Ok(handle(index, generation))
    }

    pub fn with<R>(
        &self,
        handle: u32,
        body: impl FnOnce(&mut T) -> Result<R, Thrown>,
    ) -> Result<R, Thrown> {
        let mut slots = self.slots.borrow_mut();
        let value = Self::find(&mut slots, handle).ok_or_else(|| self.stale())?;
        body(value)
    }

    pub fn remove(&self, handle: u32) -> Option<T> {
        let mut slots = self.slots.borrow_mut();
        let index = Self::index(&slots, handle)?;
        let entry = slots.entries.get_mut(index)?;
        let value = entry.value.take()?;
        entry.generation = (entry.generation + 1) & GENERATION_MASK;
        slots.free.push(index);
        Some(value)
    }

    fn index(slots: &Slots<T>, handle: u32) -> Option<usize> {
        let (index, generation) = unpack(handle)?;
        let entry = slots.entries.get(index)?;
        (entry.generation == generation && entry.value.is_some()).then_some(index)
    }

    fn find(slots: &mut Slots<T>, handle: u32) -> Option<&mut T> {
        let index = Self::index(slots, handle)?;
        slots.entries.get_mut(index)?.value.as_mut()
    }

    fn stale(&self) -> Thrown {
        Thrown::plain(format!(
            "wasm-abi: this {} was freed, or belongs to another instance",
            self.name
        ))
    }
}

pub(crate) fn handle(index: usize, generation: u32) -> u32 {
    let slot = index + 1;
    assert!(slot >> INDEX_BITS == 0, "a slot fits the handle's low bits");
    let low = u32::try_from(slot).unwrap_or(INDEX_MASK);
    (generation & GENERATION_MASK) << INDEX_BITS | low
}

pub(crate) fn unpack(handle: u32) -> Option<(usize, u32)> {
    let index = usize::try_from(handle & INDEX_MASK).ok()?.checked_sub(1)?;
    Some((index, handle >> INDEX_BITS))
}

pub trait Table<T> {
    fn add(&'static self, value: T) -> Result<u32, Thrown>;
    fn using<R>(
        &'static self,
        handle: u32,
        body: impl FnOnce(&mut T) -> Result<R, Thrown>,
    ) -> Result<R, Thrown>;
    fn release(&'static self, handle: u32) -> Option<T>;
}

#[expect(
    clippy::disallowed_methods,
    reason = "a table is the calling thread's own: only the glue on that thread holds its handles"
)]
impl<T> Table<T> for LocalKey<Handles<T>> {
    fn add(&'static self, value: T) -> Result<u32, Thrown> {
        self.with(|table| table.insert(value))
    }

    fn using<R>(
        &'static self,
        handle: u32,
        body: impl FnOnce(&mut T) -> Result<R, Thrown>,
    ) -> Result<R, Thrown> {
        self.with(|table| table.with(handle, body))
    }

    fn release(&'static self, handle: u32) -> Option<T> {
        self.with(|table| table.remove(handle))
    }
}
