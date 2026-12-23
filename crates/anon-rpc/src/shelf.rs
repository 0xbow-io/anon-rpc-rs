#![expect(
    clippy::disallowed_methods,
    reason = "a caller's thread owns the idle connections it checked in: each thread keeps one shelf per worker, so a fetch takes back the connection its thread last used without a lock, an atomic exchange or unsafe code"
)]
#![expect(
    clippy::disallowed_types,
    reason = "the closed flag and the keyed epoch only refuse later puts and takes; no connection moves through them"
)]

use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};

use tls_stream::{ChainDigest, ChainMemo, KnownChain};

use crate::client::Conn;
use crate::fetch::Origin;

pub(crate) const SHELF_MAX: usize = 64;
pub(crate) const WORKERS_ON_A_THREAD_MAX: usize = 64;
pub(crate) const KNOWN_CHAINS_MAX: usize = 16;

pub(crate) enum Fit {
    Take,
    Keep,
    Drop,
}

struct Core {
    closed: AtomicBool,
    keyed_epoch: AtomicU64,
}

pub(crate) struct Shelf {
    core: Arc<Core>,
}

struct Idle {
    conn: Box<Conn>,
    keyed_epoch: Option<u64>,
}

struct Known {
    origin: Origin,
    keyed_epoch: Option<u64>,
    chain: KnownChain,
}

struct Held {
    owner: Weak<Core>,
    idle: Vec<Idle>,
    known: Vec<Known>,
}

thread_local! {
    static HELD: RefCell<Vec<Held>> = const { RefCell::new(Vec::new()) };
}

fn with_held<R>(body: impl FnOnce(&mut Vec<Held>) -> R) -> Option<R> {
    HELD.try_with(|held| held.try_borrow_mut().ok().map(|mut held| body(&mut held)))
        .ok()
        .flatten()
}

fn is_open(owner: &Weak<Core>) -> bool {
    owner
        .upgrade()
        .is_some_and(|core| !core.closed.load(Ordering::Acquire))
}

impl Core {
    fn stale(&self, idle: &Idle) -> bool {
        self.stale_epoch(idle.keyed_epoch)
    }

    fn stale_epoch(&self, keyed_epoch: Option<u64>) -> bool {
        keyed_epoch.is_some_and(|epoch| epoch != self.keyed_epoch.load(Ordering::Acquire))
    }

    fn epoch_of(&self, origin: &Origin) -> Option<u64> {
        origin
            .key
            .is_some()
            .then(|| self.keyed_epoch.load(Ordering::Acquire))
    }
}

impl Shelf {
    pub(crate) fn new() -> Shelf {
        Shelf {
            core: Arc::new(Core {
                closed: AtomicBool::new(false),
                keyed_epoch: AtomicU64::new(0),
            }),
        }
    }

    fn owns(&self, held: &Held) -> bool {
        owns(&self.core, held)
    }

    pub(crate) fn put(&self, mut conn: Box<Conn>) {
        if self.is_closed() || sim_canary!("shelf-drops-every-connection") {
            return;
        }
        conn.rest();
        let keyed_epoch = self.core.epoch_of(&conn.origin);
        let idle = Idle { conn, keyed_epoch };
        let refused = with_held(|held| {
            let mut gone = prune(held);
            match self.mine(held) {
                Some(mine) if mine.idle.len() < SHELF_MAX => mine.idle.push(idle),
                _ => gone.push(idle),
            }
            gone
        });
        drop(refused);
    }

    fn mine<'h>(&self, held: &'h mut Vec<Held>) -> Option<&'h mut Held> {
        mine(&self.core, held)
    }

    pub(crate) fn memo(&self, origin: Origin) -> OriginMemo {
        let keyed_epoch = self.core.epoch_of(&origin);
        OriginMemo {
            core: Arc::clone(&self.core),
            origin,
            keyed_epoch,
        }
    }

    pub(crate) fn take(&self, mut fit: impl FnMut(&mut Conn) -> Fit) -> Option<Box<Conn>> {
        if self.is_closed() {
            return None;
        }
        let mut gone = Vec::new();
        let taken = with_held(|held| {
            let mine = held.iter_mut().find(|kept| self.owns(kept))?;
            let mut at = mine.idle.len();
            // Bound: each turn removes or keeps one of at most SHELF_MAX idle connections.
            while at > 0 {
                at -= 1;
                let Some(idle) = mine.idle.get_mut(at) else {
                    break;
                };
                let verdict = if self.core.stale(idle) {
                    Fit::Drop
                } else {
                    fit(&mut idle.conn)
                };
                match verdict {
                    Fit::Keep => {}
                    Fit::Take => return Some(mine.idle.swap_remove(at).conn),
                    Fit::Drop => gone.push(mine.idle.swap_remove(at)),
                }
            }
            None
        });
        drop(gone);
        taken.flatten()
    }

    pub(crate) fn forget_keyed(&self) {
        self.core.keyed_epoch.fetch_add(1, Ordering::AcqRel);
    }

    pub(crate) fn is_closed(&self) -> bool {
        self.core.closed.load(Ordering::Acquire)
    }

    pub(crate) fn close(&self) {
        if self.core.closed.swap(true, Ordering::AcqRel) {
            return;
        }
        let gone = with_held(prune);
        drop(gone);
    }
}

pub(crate) struct OriginMemo {
    core: Arc<Core>,
    origin: Origin,
    keyed_epoch: Option<u64>,
}

impl OriginMemo {
    fn current(&self) -> bool {
        !self.core.closed.load(Ordering::Acquire) && !self.core.stale_epoch(self.keyed_epoch)
    }

    fn matches(&self, known: &Known) -> bool {
        known.origin == self.origin && known.keyed_epoch == self.keyed_epoch
    }
}

impl ChainMemo for OriginMemo {
    fn partition(&self) -> &[u8] {
        self.origin.key.as_deref().unwrap_or_default().as_bytes()
    }

    fn recall(&self, digest: &ChainDigest) -> Option<KnownChain> {
        if !self.current() {
            return None;
        }
        with_held(|held| {
            let mine = held.iter().find(|kept| owns(&self.core, kept))?;
            let known = mine
                .known
                .iter()
                .find(|known| self.matches(known) && known.chain.digest() == digest)?;
            Some(known.chain.clone())
        })
        .flatten()
    }

    fn record(&self, chain: KnownChain) {
        if !self.current() {
            return;
        }
        let known = Known {
            origin: self.origin.clone(),
            keyed_epoch: self.keyed_epoch,
            chain,
        };
        let gone = with_held(|held| {
            let gone = prune(held);
            let Some(mine) = mine(&self.core, held) else {
                return gone;
            };
            let core = &self.core;
            mine.known
                .retain(|kept| !self.matches(kept) && !core.stale_epoch(kept.keyed_epoch));
            if mine.known.len() == KNOWN_CHAINS_MAX {
                mine.known.remove(0);
            }
            mine.known.push(known);
            assert!(
                mine.known.len() <= KNOWN_CHAINS_MAX,
                "a shelf keeps at most KNOWN_CHAINS_MAX chains"
            );
            gone
        });
        drop(gone);
    }
}

fn owns(core: &Arc<Core>, held: &Held) -> bool {
    Weak::as_ptr(&held.owner) == Arc::as_ptr(core) || sim_canary!("shelf-shares-across-workers")
}

fn mine<'h>(core: &Arc<Core>, held: &'h mut Vec<Held>) -> Option<&'h mut Held> {
    match held.iter().position(|kept| owns(core, kept)) {
        Some(at) => held.get_mut(at),
        None if held.len() < WORKERS_ON_A_THREAD_MAX => {
            held.push(Held {
                owner: Arc::downgrade(core),
                idle: Vec::new(),
                known: Vec::new(),
            });
            held.last_mut()
        }
        None => None,
    }
}

fn prune(held: &mut Vec<Held>) -> Vec<Idle> {
    let mut gone = Vec::new();
    held.retain_mut(|kept| {
        if is_open(&kept.owner) {
            return true;
        }
        gone.append(&mut kept.idle);
        false
    });
    gone
}

impl Drop for Shelf {
    fn drop(&mut self) {
        self.close();
    }
}
