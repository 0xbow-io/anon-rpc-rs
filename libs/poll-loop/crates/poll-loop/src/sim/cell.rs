#![expect(
    clippy::disallowed_methods,
    reason = "a simulated world runs on the thread that made it, so its state lives in that thread's cells and a step needs no lock; a cell names its thread, and a call from any other thread finds nothing"
)]

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::rc::Rc;
use std::thread::{self, ThreadId};

type Slot = Rc<RefCell<Box<dyn Any>>>;

thread_local! {
    static CELLS: RefCell<BTreeMap<u64, Slot>> = const { RefCell::new(BTreeMap::new()) };
    static NEXT: Cell<u64> = const { Cell::new(0) };
}

pub(super) struct Kept<T> {
    id: u64,
    home: ThreadId,
    kind: PhantomData<fn() -> T>,
}

impl<T: 'static> Kept<T> {
    pub(super) fn new(value: T) -> Self {
        let id = NEXT.with(|next| {
            let id = next.get();
            assert!(id < u64::MAX, "a thread makes fewer than u64::MAX cells");
            next.set(id + 1);
            id
        });
        let slot: Slot = Rc::new(RefCell::new(Box::new(value)));
        CELLS.with(|cells| cells.borrow_mut().insert(id, slot));
        Self {
            id,
            home: thread::current().id(),
            kind: PhantomData,
        }
    }

    fn slot(&self) -> Option<Slot> {
        if thread::current().id() != self.home {
            return None;
        }
        CELLS
            .try_with(|cells| cells.borrow().get(&self.id).cloned())
            .ok()
            .flatten()
    }

    pub(super) fn try_with<R>(&self, body: impl FnOnce(&mut T) -> R) -> Option<R> {
        let slot = self.slot()?;
        let mut held = slot.borrow_mut();
        held.downcast_mut::<T>().map(body)
    }

    pub(super) fn with<R>(&self, body: impl FnOnce(&mut T) -> R) -> R {
        let out = self.try_with(body);
        assert!(
            out.is_some(),
            "a simulated world runs on the thread that made it"
        );
        let Some(out) = out else {
            std::process::abort();
        };
        out
    }
}

impl<T> Drop for Kept<T> {
    fn drop(&mut self) {
        if thread::current().id() != self.home {
            return;
        }
        let slot = CELLS
            .try_with(|cells| cells.borrow_mut().remove(&self.id))
            .ok()
            .flatten();
        drop(slot);
    }
}
