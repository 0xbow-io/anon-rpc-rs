#![expect(
    clippy::disallowed_methods,
    reason = "a reactor belongs to the thread that waits on its queue: the thread-local names the one reactor whose table a poll on this thread fills, the loop's on the loop thread and a driver's on its caller's thread"
)]

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::{Arc, Weak};
use std::task::Waker;

use super::readiness::Socket;
use crate::bounds::SOCKETS_MAX;
use crate::sys;

pub(crate) const LOOP_HOME: usize = 0;

struct Entry {
    socket: Weak<Socket>,
    wakers: [Option<Waker>; 2],
}

pub(crate) struct Local {
    pub(crate) runtime: usize,
    pub(crate) home: usize,
    pub(crate) poller: Arc<sys::Poller>,
    table: RefCell<BTreeMap<usize, Entry>>,
}

thread_local! {
    static CURRENT: RefCell<Option<Rc<Local>>> = const { RefCell::new(None) };
}

fn side(write: bool) -> usize {
    usize::from(write)
}

fn bound(count: u32) -> usize {
    usize::try_from(count).unwrap_or(usize::MAX)
}

pub(crate) fn current(runtime: usize) -> Option<Rc<Local>> {
    CURRENT
        .try_with(|current| {
            let current = current.borrow();
            current
                .as_ref()
                .filter(|local| local.runtime == runtime)
                .cloned()
        })
        .ok()
        .flatten()
}

pub(crate) fn install(local: &Rc<Local>) -> bool {
    CURRENT
        .try_with(|current| {
            let mut current = current.borrow_mut();
            if current.is_some() {
                return false;
            }
            *current = Some(Rc::clone(local));
            true
        })
        .unwrap_or(false)
}

pub(crate) fn uninstall(local: &Rc<Local>) {
    let cleared = CURRENT.try_with(|current| {
        let mut current = current.borrow_mut();
        if current.as_ref().is_some_and(|kept| Rc::ptr_eq(kept, local)) {
            *current = None;
        }
    });
    cleared.unwrap_or(());
}

pub(crate) fn forget(poller: &Arc<sys::Poller>, id: usize) -> bool {
    CURRENT
        .try_with(|current| {
            let current = current.borrow();
            let Some(local) = current
                .as_ref()
                .filter(|local| Arc::ptr_eq(&local.poller, poller))
            else {
                return false;
            };
            local.remove(id);
            true
        })
        .unwrap_or(false)
}

impl Local {
    pub(crate) fn remove(&self, id: usize) {
        if let Ok(mut table) = self.table.try_borrow_mut() {
            table.remove(&id);
        }
    }

    pub(crate) fn new(runtime: usize, home: usize, poller: Arc<sys::Poller>) -> Self {
        Self {
            runtime,
            home,
            poller,
            table: RefCell::new(BTreeMap::new()),
        }
    }

    pub(crate) fn adopt(&self, id: usize, socket: Weak<Socket>) {
        let mut table = self.table.borrow_mut();
        if let Some(entry) = table.get_mut(&id) {
            entry.socket = socket;
            return;
        }
        if socket.strong_count() == 0 {
            return;
        }
        if table.len() >= bound(SOCKETS_MAX) {
            table.retain(|_, entry| entry.socket.strong_count() > 0);
        }
        assert!(
            table.len() < bound(SOCKETS_MAX),
            "every live socket holds a permit"
        );
        table.insert(
            id,
            Entry {
                socket,
                wakers: [None, None],
            },
        );
    }

    pub(crate) fn park(&self, id: usize, write: bool, waker: &Waker) -> bool {
        let mut table = self.table.borrow_mut();
        let Some(slot) = table
            .get_mut(&id)
            .and_then(|entry| entry.wakers.get_mut(side(write)))
        else {
            return false;
        };
        match slot {
            Some(kept) => kept.clone_from(waker),
            None => *slot = Some(waker.clone()),
        }
        true
    }

    pub(crate) fn park_seen(&self, id: usize, write: bool, seen: u32, waker: Waker) -> Option<Waker> {
        let mut table = self.table.borrow_mut();
        let Some(entry) = table.get_mut(&id) else {
            return Some(waker);
        };
        let changed = entry
            .socket
            .upgrade()
            .is_none_or(|socket| socket.edges().seen(write) != seen);
        let Some(slot) = entry.wakers.get_mut(side(write)).filter(|_| !changed) else {
            return Some(waker);
        };
        *slot = Some(waker);
        None
    }

    pub(crate) fn dispatch(&self, ready: sys::Readiness, woken: &mut Vec<Waker>) -> bool {
        let mut table = self.table.borrow_mut();
        let Some(entry) = table.get_mut(&ready.token) else {
            return false;
        };
        let Some(socket) = entry.socket.upgrade() else {
            table.remove(&ready.token);
            return true;
        };
        let edges = socket.edges();
        if ready.ended {
            edges.end();
        }
        for (write, edge) in [(false, ready.read), (true, ready.write)] {
            if !edge {
                continue;
            }
            edges.bump(write);
            if let Some(slot) = entry.wakers.get_mut(side(write)) {
                woken.extend(slot.take());
            }
        }
        true
    }

    pub(crate) fn wake_all(&self) {
        let table = std::mem::take(&mut *self.table.borrow_mut());
        for entry in table.into_values() {
            for waker in entry.wakers.into_iter().flatten() {
                waker.wake();
            }
        }
    }
}
