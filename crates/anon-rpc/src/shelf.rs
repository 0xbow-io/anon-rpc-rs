#![expect(
    clippy::disallowed_methods,
    reason = "a caller's thread owns the idle connections it checked in: each thread keeps one shelf per worker, so a fetch takes back the connection its thread last used without a lock, an atomic exchange or unsafe code"
)]
#![expect(
    clippy::disallowed_types,
    reason = "the closed flag and the keyed epoch only refuse later puts and takes; no connection moves through them"
)]

use std::cell::RefCell;
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Waker};

use channel::{mpsc, oneshot};
use http_url::Url;
use tls_stream::{ChainDigest, ChainMemo, KnownChain};

use crate::Error;
use crate::client::Conn;
use crate::fetch::Origin;
use crate::multiplex::{Drive, Mux, Task};

pub(crate) const SHELF_MAX: usize = 64;
pub(crate) const WORKERS_ON_A_THREAD_MAX: usize = 64;
pub(crate) const KNOWN_CHAINS_MAX: usize = 16;
pub(crate) const LINKS_MAX: usize = 64;
pub(crate) const LINKS_MEMORY_MAX: usize = 1024;
pub(crate) const OPEN_MAX: usize = 64;
pub(crate) const CONNECTING_PER_KEY_MAX: usize = 64;
pub(crate) const CONNECTING_MAX: usize = 1024;
pub(crate) const WAITERS_MAX: u32 = 64;
pub(crate) const WANTED_MAX: usize = 256;
pub(crate) const COMING_MAX: usize = SHELF_MAX;

pub(crate) type Freed = oneshot::Receiver<Box<Conn>>;

#[derive(Clone)]
pub(crate) enum Joined {
    Http2(Mux),
    Http1,
    Failed(Error),
}

pub(crate) type Waiter = oneshot::Sender<Joined>;

pub(crate) enum Link {
    Lead(Leading),
    Join(oneshot::Receiver<Joined>),
    Http1,
}

pub(crate) struct Leading {
    waiters: mpsc::Receiver<Waiter>,
    first: Option<Waiter>,
    lead: u64,
    alone: bool,
}

pub(crate) enum Offer {
    Both(Leading),
    Alone(Lone),
}

pub(crate) struct Lone {
    _waiters: mpsc::Receiver<Waiter>,
}

impl Leading {
    pub(crate) fn offer(mut self, registry: &Shelf, origin: &Origin) -> Offer {
        if !self.alone || sim_canary!("mux-lone-offers-h2") {
            return Offer::Both(self);
        }
        let mut quiet = Context::from_waker(Waker::noop());
        if !sim_canary!("mux-leaves-a-waiter")
            && let Poll::Ready(Some(waiter)) = self.waiters.poll_recv(&mut quiet)
        {
            self.first = Some(waiter);
            return Offer::Both(self);
        }
        if !registry.mark_lone(origin, self.lead) {
            return Offer::Both(self);
        }
        Offer::Alone(Lone {
            _waiters: self.waiters,
        })
    }

    pub(crate) fn answer(mut self, joined: &Joined) {
        if let Some(waiter) = self.first.take() {
            drop(waiter.send(joined.clone()));
        }
        let mut quiet = Context::from_waker(Waker::noop());
        // Bound: the queue holds at most WAITERS_MAX waiters, and each turn takes one.
        for _ in 0..WAITERS_MAX {
            let Poll::Ready(Some(waiter)) = self.waiters.poll_recv(&mut quiet) else {
                return;
            };
            drop(waiter.send(joined.clone()));
        }
    }
}

enum Way {
    Connecting(mpsc::Sender<Waiter>, u64),
    Lone(mpsc::Sender<Waiter>),
    Open(Mux, Option<Box<Task>>, Carried),
    Grouped,
    Http1,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Carried {
    One,
    More,
}

struct Kept {
    origin: Origin,
    keyed_epoch: Option<u64>,
    way: Way,
}

pub(crate) enum Fit {
    Take,
    Keep,
    Drop,
}

pub(crate) struct Live;

struct Core {
    closed: AtomicBool,
    keyed_epoch: AtomicU64,
    leads: AtomicU64,
    live: Arc<Live>,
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

struct Wanted {
    origin: Origin,
    keyed_epoch: Option<u64>,
    taker: oneshot::Sender<Box<Conn>>,
}

struct Coming {
    origin: Origin,
    keyed_epoch: Option<u64>,
    conn: Freed,
}

struct Held {
    owner: Weak<Core>,
    idle: Vec<Idle>,
    wanted: Vec<Wanted>,
    coming: Vec<Coming>,
    known: Vec<Known>,
    ways: Ways,
}

impl Held {
    fn land(&mut self) -> Vec<Idle> {
        let mut quiet = Context::from_waker(Waker::noop());
        let mut landed = Vec::new();
        self.coming
            .retain_mut(|coming| match Pin::new(&mut coming.conn).poll(&mut quiet) {
                Poll::Pending => true,
                Poll::Ready(Err(_)) => false,
                Poll::Ready(Ok(conn)) => {
                    landed.push(Idle {
                        conn,
                        keyed_epoch: coming.keyed_epoch,
                    });
                    false
                }
            });
        landed
            .into_iter()
            .filter_map(|idle| self.keep(idle))
            .collect()
    }

    fn keep(&mut self, idle: Idle) -> Option<Idle> {
        let idle = self.hand_over(idle)?;
        if self.idle.len() >= SHELF_MAX {
            return Some(idle);
        }
        self.idle.push(idle);
        None
    }

    fn hand_over(&mut self, mut idle: Idle) -> Option<Idle> {
        // Bound: each turn removes one of at most WANTED_MAX waiting calls.
        while let Some(at) = self.wanted.iter().position(|wanted| {
            wanted.origin == idle.conn.origin && wanted.keyed_epoch == idle.keyed_epoch
        }) {
            match self.wanted.remove(at).taker.send(idle.conn) {
                Ok(()) => return None,
                Err(conn) => idle.conn = conn,
            }
        }
        Some(idle)
    }
}

struct Keyed {
    key: Option<Arc<str>>,
    ways: Vec<Kept>,
    settled: usize,
    connecting: usize,
    open: usize,
}

#[derive(Default)]
struct Ways {
    keys: Vec<Keyed>,
    settled: usize,
    connecting: usize,
    open: usize,
}

impl Ways {
    fn find(&mut self, key: Option<&str>) -> Option<&mut Keyed> {
        let at = self
            .keys
            .iter()
            .rposition(|keyed| keyed.key.as_deref() == key)?;
        if at + 1 < self.keys.len() {
            let keyed = self.keys.remove(at);
            self.drop_empty_last();
            self.keys.push(keyed);
        }
        self.keys.last_mut()
    }

    fn drop_empty_last(&mut self) {
        if self.keys.last().is_some_and(|keyed| keyed.ways.is_empty()) {
            self.keys.pop();
        }
    }

    fn touch(&mut self, key: Option<&Arc<str>>) -> Option<&mut Keyed> {
        if self.find(key.map(|key| &**key)).is_none() {
            self.drop_empty_last();
            self.keys.push(Keyed {
                key: key.cloned(),
                ways: Vec::with_capacity(1),
                settled: 0,
                connecting: 0,
                open: 0,
            });
        }
        self.keys.last_mut()
    }

    fn recount(&mut self, at: usize) {
        let Some(keyed) = self.keys.get_mut(at) else {
            return;
        };
        let (connecting, open) = keyed.ways.iter().fold((0, 0), |(connecting, open), kept| {
            (
                connecting + usize::from(is_connecting(kept)),
                open + usize::from(matches!(kept.way, Way::Open(..))),
            )
        });
        let settled = keyed.ways.len() - connecting;
        self.settled = self.settled - keyed.settled + settled;
        self.connecting = self.connecting - keyed.connecting + connecting;
        self.open = self.open - keyed.open + open;
        keyed.settled = settled;
        keyed.connecting = connecting;
        keyed.open = open;
    }

    fn close(&mut self) {
        let Some(at) = self.keys.len().checked_sub(1) else {
            return;
        };
        self.recount(at);
        assert!(
            self.settled <= LINKS_MEMORY_MAX
                && self.connecting <= CONNECTING_MAX
                && self.open <= OPEN_MAX,
            "a shelf keeps at most LINKS_MEMORY_MAX settled ways, CONNECTING_MAX handshakes and OPEN_MAX connections"
        );
    }

    fn lead(
        &mut self,
        core: &Core,
        origin: &Origin,
        found: Option<usize>,
        alone: bool,
    ) -> Option<Link> {
        let last = self.keys.len() - 1;
        if let Some(at) = found
            && let Some(keyed) = self.keys.get_mut(last)
        {
            keyed.ways.swap_remove(at);
        }
        self.recount(last);
        if !self.room_to_connect() {
            self.close();
            return None;
        }
        let (sender, waiters) = mpsc::channel(WAITERS_MAX);
        let lead = core.leads.fetch_add(1, Ordering::Relaxed);
        let keyed = self.touch(origin.key.as_ref())?;
        keyed.ways.push(Kept {
            origin: origin.clone(),
            keyed_epoch: core.epoch_of(origin),
            way: Way::Connecting(sender, lead),
        });
        self.close();
        Some(Link::Lead(Leading {
            waiters,
            first: None,
            lead,
            alone,
        }))
    }

    fn room_to_connect(&mut self) -> bool {
        if sim_canary!("shelf-ways-cross-keys") {
            return self.settled + self.connecting < LINKS_MAX || self.evict_oldest();
        }
        let keyed = self.keys.last().map_or(0, |keyed| keyed.connecting);
        keyed < CONNECTING_PER_KEY_MAX && self.connecting < CONNECTING_MAX
    }

    fn remember(&mut self, key: Option<&Arc<str>>, kept: Kept) -> bool {
        let last = self.keys.len() - 1;
        self.recount(last);
        let full = self
            .keys
            .get(last)
            .is_some_and(|keyed| keyed.settled >= LINKS_MAX);
        if full {
            let evicted = self
                .keys
                .get_mut(last)
                .is_some_and(|keyed| evict(&mut keyed.ways));
            self.recount(last);
            if !evicted {
                return false;
            }
        }
        let bound = if sim_canary!("shelf-ways-cross-keys") {
            LINKS_MAX
        } else {
            LINKS_MEMORY_MAX
        };
        if self.settled >= bound && !self.evict_oldest() {
            return false;
        }
        if matches!(kept.way, Way::Open(..)) && self.open >= OPEN_MAX && !self.release_oldest() {
            return false;
        }
        let Some(keyed) = self.touch(key) else {
            return false;
        };
        keyed.ways.push(kept);
        true
    }

    fn release_oldest(&mut self) -> bool {
        let Some(at) = self.keys.iter().position(|keyed| keyed.open > 0) else {
            return false;
        };
        let released = self.keys.get_mut(at).is_some_and(|keyed| {
            let Some(open) = keyed
                .ways
                .iter()
                .position(|kept| matches!(kept.way, Way::Open(..)))
            else {
                return false;
            };
            let grouped = keyed.ways.get(open).is_some_and(
                |kept| matches!(kept.way, Way::Open(_, _, carried) if remembers(carried)),
            );
            if grouped && let Some(kept) = keyed.ways.get_mut(open) {
                kept.way = Way::Grouped;
            } else {
                keyed.ways.remove(open);
            }
            true
        });
        self.recount(at);
        if at + 1 < self.keys.len() && self.keys.get(at).is_some_and(|keyed| keyed.ways.is_empty())
        {
            self.keys.remove(at);
        }
        released
    }

    fn evict_oldest(&mut self) -> bool {
        let Some(at) = self.keys.iter().position(|keyed| keyed.settled > 0) else {
            return false;
        };
        let evicted = self
            .keys
            .get_mut(at)
            .is_some_and(|keyed| evict(&mut keyed.ways));
        self.recount(at);
        if at + 1 < self.keys.len() && self.keys.get(at).is_some_and(|keyed| keyed.ways.is_empty())
        {
            self.keys.remove(at);
        }
        evicted
    }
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
                leads: AtomicU64::new(0),
                live: Arc::new(Live),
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
        let was_lone = conn.lone.is_some();
        if !conn.shelve() {
            return;
        }
        let key = conn.origin.key.clone();
        let keyed_epoch = self.core.epoch_of(&conn.origin);
        let idle = Idle { conn, keyed_epoch };
        let refused = with_held(|held| {
            let mut gone = prune(held);
            let Some(mine) = self.mine(held) else {
                gone.push(idle);
                return gone;
            };
            if was_lone && let Some(keyed) = mine.ways.touch(key.as_ref()) {
                tidy(&self.core, &mut keyed.ways);
                mine.ways.close();
            }
            gone.extend(mine.keep(idle));
            gone
        });
        drop(refused);
    }

    pub(crate) fn want(&self, origin: &Origin) -> Option<Freed> {
        if self.is_closed() || sim_canary!("shelf-forgets-waiting-calls") {
            return None;
        }
        let keyed_epoch = self.core.epoch_of(origin);
        with_held(|held| {
            let wanted = &mut self.mine(held)?.wanted;
            still_wanted(wanted);
            if wanted.len() >= WANTED_MAX {
                return None;
            }
            let (taker, freed) = oneshot::channel();
            wanted.push(Wanted {
                origin: origin.clone(),
                keyed_epoch,
                taker,
            });
            Some(freed)
        })
        .flatten()
    }

    pub(crate) fn expect(&self, origin: &Origin) -> Option<oneshot::Sender<Box<Conn>>> {
        if self.is_closed() {
            return None;
        }
        let keyed_epoch = self.core.epoch_of(origin);
        with_held(|held| {
            let coming = &mut self.mine(held)?.coming;
            if coming.len() >= COMING_MAX {
                return None;
            }
            let (sender, conn) = oneshot::channel();
            coming.push(Coming {
                origin: origin.clone(),
                keyed_epoch,
                conn,
            });
            Some(sender)
        })
        .flatten()
    }

    pub(crate) fn join_coming(&self, origin: &Origin) -> Option<Freed> {
        let keyed_epoch = self.core.epoch_of(origin);
        with_held(|held| {
            let coming = &mut self.mine(held)?.coming;
            let at = coming
                .iter()
                .position(|each| each.origin == *origin && each.keyed_epoch == keyed_epoch)?;
            Some(coming.remove(at).conn)
        })
        .flatten()
    }

    pub(crate) fn live(&self) -> Arc<Live> {
        Arc::clone(&self.core.live)
    }

    pub(crate) fn spoken_for(&self, origin: &Origin) -> usize {
        with_held(|held| {
            let Some(mine) = self.mine(held) else {
                return 0;
            };
            still_wanted(&mut mine.wanted);
            if sim_canary!("spares-ignore-other-hosts") {
                let idle = mine.idle.iter().filter(|idle| idle.conn.origin == *origin);
                return idle.count();
            }
            let others = Arc::strong_count(&self.core.live).saturating_sub(2);
            others + mine.wanted.len() + mine.coming.len()
        })
        .unwrap_or(0)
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
            gone.append(&mut mine.land());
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

    pub(crate) fn mux(&self, url: &Url, key: Option<&str>) -> Option<Drive> {
        if self.is_closed() {
            return None;
        }
        with_held(|held| {
            let mine = held.iter_mut().find(|kept| self.owns(kept))?;
            if mine.ways.keys.is_empty() {
                return None;
            }
            let core = &self.core;
            if sim_canary!("mux-shared-across-keys") {
                return mine.ways.keys.iter_mut().find_map(|keyed| {
                    keyed
                        .ways
                        .iter_mut()
                        .find_map(|kept| take_way(core, kept, url, key))
                });
            }
            let keyed = mine.ways.find(key)?;
            if keyed.open == 0 {
                return None;
            }
            tidy(core, &mut keyed.ways);
            let found = keyed
                .ways
                .iter_mut()
                .find_map(|kept| take_way(core, kept, url, key));
            mine.ways.close();
            found
        })
        .flatten()
    }

    pub(crate) fn park(&self, task: Box<Task>) -> Result<(), Box<Task>> {
        if self.is_closed() {
            return Err(task);
        }
        let core = &self.core;
        let mut task = Some(task);
        with_held(|held| {
            let mine = held.iter_mut().find(|kept| owns(core, kept))?;
            let parking = task.as_mut()?;
            let origin = parking.origin();
            let keyed = mine.ways.touch(origin.key.as_ref())?;
            let found = keyed
                .ways
                .iter_mut()
                .find(|kept| same_way(core, kept, origin));
            if let Some(kept) = found
                && let Way::Open(mux, parked, _) = &mut kept.way
                && parked.is_none()
                && mux.drives(parking)
            {
                *mux = parking.reopen();
                *parked = task.take();
            }
            mine.ways.close();
            Some(())
        });
        task.map_or(Ok(()), Err)
    }

    pub(crate) fn link(&self, origin: &Origin) -> Option<Link> {
        if self.is_closed() {
            return None;
        }
        let core = &self.core;
        with_held(|held| {
            let ways = &mut mine(core, held)?.ways;
            let keyed = ways.touch(origin.key.as_ref())?;
            tidy(core, &mut keyed.ways);
            let found = keyed
                .ways
                .iter()
                .position(|kept| same_way(core, kept, origin));
            let alone = match found
                .and_then(|at| keyed.ways.get(at))
                .map(|kept| &kept.way)
            {
                Some(Way::Http1) => Some(Link::Http1),
                Some(Way::Open(..)) => None,
                Some(Way::Connecting(waiters, _)) => join(waiters),
                Some(Way::Lone(_) | Way::Grouped) => {
                    return ways.lead(core, origin, found, false);
                }
                None => return ways.lead(core, origin, found, true),
            };
            ways.close();
            alone
        })
        .flatten()
    }

    fn mark_lone(&self, origin: &Origin, lead: u64) -> bool {
        let core = &self.core;
        with_held(|held| {
            let ways = &mut held.iter_mut().find(|kept| owns(core, kept))?.ways;
            let keyed = ways.touch(origin.key.as_ref())?;
            let at = keyed.ways.iter().position(|kept| {
                same_way(core, kept, origin)
                    && matches!(kept.way, Way::Connecting(_, id) if id == lead)
            });
            let Some(kept) = at.map(|at| keyed.ways.swap_remove(at)) else {
                ways.close();
                return None;
            };
            let way = match kept.way {
                Way::Connecting(sender, _) => Way::Lone(sender),
                way => way,
            };
            let kept = Kept { way, ..kept };
            let remembered = ways.remember(origin.key.as_ref(), kept);
            ways.close();
            remembered.then_some(())
        })
        .flatten()
        .is_some()
    }

    pub(crate) fn settle(&self, origin: &Origin, joined: &Joined) {
        let way = match joined {
            Joined::Http2(mux) => Some(Way::Open(mux.clone(), None, Carried::One)),
            Joined::Http1 if sim_canary!("mux-grouped-after-http1") => Some(Way::Grouped),
            Joined::Http1 if !sim_canary!("mux-forgets-http1") => Some(Way::Http1),
            Joined::Http1 | Joined::Failed(_) => None,
        };
        let core = &self.core;
        let gone = with_held(|held| {
            let gone = prune(held);
            let Some(mine) = mine(core, held) else {
                return gone;
            };
            if let Some(keyed) = mine.ways.touch(origin.key.as_ref()) {
                keyed.ways.retain(|kept| !same_way(core, kept, origin));
            }
            if let Some(way) = way {
                let kept = Kept {
                    origin: origin.clone(),
                    keyed_epoch: core.epoch_of(origin),
                    way,
                };
                mine.ways.remember(origin.key.as_ref(), kept);
            }
            mine.ways.close();
            gone
        });
        drop(gone);
    }

    pub(crate) fn is_current(&self, keyed_epoch: Option<u64>) -> bool {
        !self.is_closed() && !self.core.stale_epoch(keyed_epoch)
    }

    pub(crate) fn epoch_of(&self, origin: &Origin) -> Option<u64> {
        self.core.epoch_of(origin)
    }

    pub(crate) fn forget_keyed(&self) {
        self.core.keyed_epoch.fetch_add(1, Ordering::AcqRel);
    }

    pub(crate) fn is_closed(&self) -> bool {
        self.core.closed.load(Ordering::Acquire)
    }

    pub(crate) fn close(&self) {
        self.core.closed.store(true, Ordering::Release);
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

fn join(waiters: &mpsc::Sender<Waiter>) -> Option<Link> {
    if sim_canary!("mux-waiter-opens-its-own") {
        return None;
    }
    let (waiter, joined) = oneshot::channel();
    let mut offered = Some(waiter);
    let handed = waiters.try_send(&mut offered);
    (matches!(handed, Poll::Ready(Ok(()))) && offered.is_none()).then_some(Link::Join(joined))
}

fn is_connecting(kept: &Kept) -> bool {
    matches!(kept.way, Way::Connecting(..))
}

fn evict(ways: &mut Vec<Kept>) -> bool {
    let remembered = ways
        .iter()
        .position(|kept| matches!(kept.way, Way::Http1 | Way::Lone(_) | Way::Grouped));
    let open = || {
        ways.iter()
            .position(|kept| matches!(kept.way, Way::Open(..)))
    };
    let Some(at) = remembered.or_else(open) else {
        return false;
    };
    ways.remove(at);
    true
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
                wanted: Vec::new(),
                coming: Vec::new(),
                known: Vec::new(),
                ways: Ways::default(),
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
        gone.append(&mut kept.land());
        gone.append(&mut kept.idle);
        kept.ways = Ways::default();
        false
    });
    gone
}

fn still_wanted(wanted: &mut Vec<Wanted>) {
    let mut quiet = Context::from_waker(Waker::noop());
    wanted.retain_mut(|wanted| wanted.taker.poll_canceled(&mut quiet).is_pending());
}

fn is_live(way: &Way) -> bool {
    match way {
        Way::Connecting(waiters, _) | Way::Lone(waiters) => {
            !matches!(waiters.try_send(&mut None), Poll::Ready(Err(_)))
        }
        Way::Open(mux, _, _) => mux.is_open(),
        Way::Grouped | Way::Http1 => true,
    }
}

fn tidy(core: &Core, ways: &mut Vec<Kept>) {
    ways.retain_mut(|kept| {
        if core.stale_epoch(kept.keyed_epoch) {
            return false;
        }
        if is_live(&kept.way) {
            return true;
        }
        let Way::Open(_, _, carried) = kept.way else {
            return false;
        };
        if remembers(carried) {
            kept.way = Way::Grouped;
            return true;
        }
        false
    });
}

fn remembers(carried: Carried) -> bool {
    let alone = carried == Carried::One && !sim_canary!("mux-remembers-a-lone-connection");
    !alone && !sim_canary!("mux-forgets-grouped")
}

fn take_way(core: &Core, kept: &mut Kept, url: &Url, key: Option<&str>) -> Option<Drive> {
    let found = serves(core, kept, url, key);
    let Way::Open(mux, parked, carried) = &mut kept.way else {
        return None;
    };
    if !found {
        return None;
    }
    *carried = Carried::More;
    match parked.take() {
        Some(task) => Some(Drive::Own(task)),
        None => Some(Drive::Shared(mux.clone())),
    }
}

fn serves(core: &Core, kept: &Kept, url: &Url, key: Option<&str>) -> bool {
    let key = if sim_canary!("mux-shared-across-keys") {
        kept.origin.key.as_deref()
    } else {
        key
    };
    let keyed_epoch = key.map(|_| core.keyed_epoch.load(Ordering::Acquire));
    kept.keyed_epoch == keyed_epoch && kept.origin.serves(url, key)
}

fn same_way(core: &Core, kept: &Kept, origin: &Origin) -> bool {
    let key_matches = kept.origin.key == origin.key || sim_canary!("mux-shared-across-keys");
    key_matches
        && kept.origin.host == origin.host
        && kept.origin.port == origin.port
        && kept.origin.https == origin.https
        && kept.keyed_epoch == core.epoch_of(origin)
}

impl Drop for Shelf {
    fn drop(&mut self) {
        self.close();
    }
}
