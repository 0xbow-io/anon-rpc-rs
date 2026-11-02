//! Workers for isolation groups under one budget (SPEC §5.2).

use std::{
    collections::{HashMap, VecDeque},
    fmt,
    sync::{
        Arc, Mutex, Weak,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

use http::{Request, Response};
use tokio::sync::oneshot;
use tokio_util::sync::CancellationToken;

use crate::{
    AnonRpcWorker, Body, Error, ErrorCode,
    replacing::{BoxFuture, Refused, Replacing, ReplacingOptions, Start},
};

mod group;

pub(crate) use group::{Group, Use};

/// The budget and deadlines of a [`WorkerPool`].
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct WorkerPoolOptions {
    /// The most workers alive at once, over every group and every spare.
    pub max_workers: usize,
    /// How many workers to keep started for groups that have none, from the
    /// first [`group`](WorkerPool::group) call on. The next group to start a
    /// worker takes one, and the pool starts another while the budget
    /// allows.
    pub spare: usize,
    /// How long a group's worker can go with no call pending before it is
    /// closed; the group's next call starts another. A response body still
    /// being read does not count as a call pending.
    pub idle_close: Option<Duration>,
    /// Each group's [`ReplacingOptions::call_timeout`].
    pub call_timeout: Option<Duration>,
    /// Each group's [`ReplacingOptions::ready_timeout`], which also bounds a
    /// group's wait for a place in the budget.
    pub ready_timeout: Option<Duration>,
}

impl WorkerPoolOptions {
    /// At most `max_workers` workers, `spare` at 0, and every deadline unset.
    pub fn new(max_workers: usize) -> Self {
        Self {
            max_workers,
            spare: 0,
            idle_close: None,
            call_timeout: None,
            ready_timeout: None,
        }
    }

    /// Fails with [`ErrorCode::Unsupported`] when `max_workers` is 0 or
    /// `spare` exceeds it, as [`WorkerPool::new`] does.
    pub fn check(&self) -> Result<(), Error> {
        if self.max_workers == 0 {
            return Err(Error::new(
                ErrorCode::Unsupported,
                "max_workers must be at least 1",
            ));
        }
        if self.spare > self.max_workers {
            return Err(Error::new(
                ErrorCode::Unsupported,
                "spare must not exceed max_workers",
            ));
        }
        Ok(())
    }
}

/// Workers for isolation groups under one budget, as the anon-rpc
/// specification's `WorkerPool` (§5.2).
///
/// Each group is a separate replacing worker
/// ([`AnonRpcWorker::replacing`]), so calls in two groups never share a
/// worker, and the pool counts every worker alive, spares included, against
/// [`max_workers`](WorkerPoolOptions::max_workers). A group that needs a
/// worker past the budget waits, first come, first served, until a group
/// closes, idles out or retires a worker; the wait counts toward
/// [`ready_timeout`](WorkerPoolOptions::ready_timeout). While groups wait,
/// the least recently used groups holding a worker are drained: their later
/// calls start a new worker, which waits like any other, and their worker
/// closes once no call or response body is pending on it, or at the call
/// deadline. Which traffic shares a group is the host's policy. A worker of
/// any group or spare that refuses a specifier pinning a bundle other than
/// its `expected_worker_hash` fails every later start, and later
/// [`group`](Self::group) calls, with that error, and the pool starts no
/// worker again until it is closed; a group's worker already running or
/// starting meets its own hash check. Clones share one pool; dropping the
/// last clone closes it.
#[derive(Clone)]
pub struct WorkerPool {
    handle: Arc<PoolHandle>,
}

impl fmt::Debug for WorkerPool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkerPool").finish_non_exhaustive()
    }
}

struct PoolHandle {
    pool: Arc<Pool>,
}

impl Drop for PoolHandle {
    fn drop(&mut self) {
        self.pool.close();
    }
}

struct Pool {
    start: Arc<dyn Fn() -> AnonRpcWorker + Send + Sync>,
    options: WorkerPoolOptions,
    runtime: tokio::runtime::Handle,
    /// Lock order: this state or a group's state first, then a worker use's
    /// state (`group.rs`); this state and a group's are never held together.
    state: Mutex<PoolState>,
    /// Advances at each call or `ready` on any group, to rank groups by use.
    clock: AtomicU64,
}

#[derive(Default)]
struct PoolState {
    groups: HashMap<String, Arc<Group>>,
    spares: VecDeque<Spare>,
    /// Spares counted in `live` whose worker is not yet in `spares`.
    spares_starting: usize,
    waiting: VecDeque<oneshot::Sender<()>>,
    live: usize,
    next_spare: u64,
    /// The use each worker holding a place serves, until the worker closes.
    holders: HashMap<u64, Weak<Use>>,
    next_holder: u64,
    closed: bool,
    /// The hash refusal that fails every later start (§5.2).
    refused: Option<Error>,
}

struct Spare {
    id: u64,
    worker: AnonRpcWorker,
    place: Place,
}

/// What a group's start takes: a spare, or a place to start a worker in.
enum Acquired {
    Spare(Spare),
    Place(Place),
}

impl WorkerPool {
    /// A pool whose groups start each worker with `start`.
    ///
    /// Fails with [`ErrorCode::Unsupported`] when `max_workers` is 0 or
    /// `spare` exceeds it.
    ///
    /// # Panics
    ///
    /// Panics when called outside a Tokio runtime.
    pub fn new<F>(start: F, options: WorkerPoolOptions) -> Result<WorkerPool, Error>
    where
        F: Fn() -> AnonRpcWorker + Send + Sync + 'static,
    {
        let Ok(runtime) = tokio::runtime::Handle::try_current() else {
            panic!("WorkerPool::new must be called from within a Tokio runtime");
        };
        options.check()?;
        Ok(WorkerPool {
            handle: Arc::new(PoolHandle {
                pool: Arc::new(Pool {
                    start: Arc::new(start),
                    options,
                    runtime,
                    state: Mutex::default(),
                    clock: AtomicU64::new(0),
                }),
            }),
        })
    }

    /// The group named `key`, made on first use, as a worker handle. Every
    /// call for one key returns the same group until it is closed; dropping
    /// the handles leaves it open. Fails with
    /// [`ErrorCode::Closed`] once the pool is closed, and with the refusal
    /// once a worker has refused its specifier's bundle hash.
    pub fn group(&self, key: &str) -> Result<AnonRpcWorker, Error> {
        self.group_in(key, self.handle.pool.options.idle_close)
    }

    /// [`group`](Self::group), with `idle_close` in place of the pool's for a
    /// group this call makes.
    pub fn group_with_idle_close(
        &self,
        key: &str,
        idle_close: Duration,
    ) -> Result<AnonRpcWorker, Error> {
        self.group_in(key, Some(idle_close))
    }

    fn group_in(&self, key: &str, idle_close: Option<Duration>) -> Result<AnonRpcWorker, Error> {
        let pool = &self.handle.pool;
        let group = {
            let mut state = pool.lock();
            if state.closed {
                return Err(Error::closed());
            }
            if let Some(refused) = &state.refused {
                return Err(refused.clone());
            }
            if let Some(group) = state.groups.get(key) {
                return Ok(AnonRpcWorker::with_group(group.clone()));
            }
            let group = Arc::new(Group::new(key, pool.clone(), idle_close));
            state.groups.insert(key.to_owned(), group.clone());
            group
        };
        pool.refill();
        Ok(AnonRpcWorker::with_group(group))
    }

    /// Close every group and spare; groups waiting for a place and later
    /// calls fail with [`ErrorCode::Closed`].
    pub fn close(&self) {
        self.handle.pool.close();
    }

    /// How many groups wait for a place.
    #[cfg(test)]
    pub(crate) fn waiting(&self) -> usize {
        self.handle.pool.lock().waiting.len()
    }
}

impl Pool {
    fn lock(&self) -> std::sync::MutexGuard<'_, PoolState> {
        self.state.lock().expect("pool lock")
    }

    fn close(&self) {
        let (groups, spares) = {
            let mut state = self.lock();
            if state.closed {
                return;
            }
            state.closed = true;
            state.waiting.clear();
            (
                state
                    .groups
                    .drain()
                    .map(|(_, group)| group)
                    .collect::<Vec<_>>(),
                state.spares.drain(..).collect::<Vec<_>>(),
            )
        };
        for group in groups {
            group.close();
        }
        for spare in spares {
            spare.worker.close();
        }
    }

    /// A replacing worker for a group's `held` use, which starts each worker
    /// here.
    fn replacing(self: &Arc<Self>, held: Weak<Use>) -> Replacing {
        let pool = Arc::downgrade(self);
        let refusing = pool.clone();
        let start: Start = Arc::new(move |lifetime| {
            let pool = pool.clone();
            let held = held.clone();
            Box::pin(async move {
                match pool.upgrade() {
                    Some(pool) => pool.start(lifetime, held).await,
                    None => Err(Error::closed()),
                }
            })
        });
        let options = ReplacingOptions {
            call_timeout: self.options.call_timeout,
            ready_timeout: self.options.ready_timeout,
        };
        let refused: Refused = Arc::new(move |error| {
            if let Some(pool) = refusing.upgrade() {
                pool.refuse(error);
            }
        });
        Replacing::new(start, options, self.runtime.clone(), Some(refused))
    }

    /// A worker refused its specifier's bundle hash: fail every waiting and
    /// later start with `error`, and start no worker again.
    fn refuse(&self, error: &Error) {
        let spares = {
            let mut state = self.lock();
            if state.closed || state.refused.is_some() {
                return;
            }
            state.refused = Some(error.clone());
            // Dropping a wait fails it with the refusal.
            state.waiting.clear();
            state.spares.drain(..).collect::<Vec<_>>()
        };
        for spare in spares {
            spare.worker.close();
        }
    }

    // A group's worker holds its place in the budget until `lifetime`, its
    // lifetime, is cancelled.
    async fn start(
        self: Arc<Self>,
        lifetime: CancellationToken,
        held: Weak<Use>,
    ) -> Result<AnonRpcWorker, Error> {
        // A start already ended takes no spare, which would be closed as soon
        // as it was handed over.
        if lifetime.is_cancelled() {
            return Err(Error::closed());
        }
        let (spare, place) = match self.acquire().await? {
            Acquired::Spare(Spare { worker, place, .. }) => (Some(worker), place),
            Acquired::Place(place) => (None, place),
        };
        // Held before any host code runs, so that a close after the check
        // finds it.
        let holder = {
            let mut state = self.lock();
            let rejected = match &state.refused {
                Some(refused) => Some(refused.clone()),
                None => (state.closed || lifetime.is_cancelled()).then(Error::closed),
            };
            if let Some(error) = rejected {
                drop(state);
                if let Some(spare) = spare {
                    spare.close();
                }
                return Err(error);
            }
            let id = state.next_holder;
            state.next_holder += 1;
            state.holders.insert(id, held);
            id
        };
        let worker = match spare {
            Some(spare) => {
                self.refill();
                spare
            }
            None => {
                let _runtime = self.runtime.enter();
                (self.start)()
            }
        };
        let pool = self.clone();
        let closing = worker.clone();
        self.runtime.spawn(async move {
            lifetime.cancelled().await;
            closing.close();
            pool.lock().holders.remove(&holder);
            drop(place);
        });
        // A group that took a place while others still wait may itself be
        // drained.
        self.turnover();
        Ok(worker)
    }

    /// Drain as many holders as there are waiting groups no drained holder
    /// will free a place for, least recently used first. The pool lock covers
    /// choosing and marking them, so turnovers running at once never drain
    /// more than the waiting groups need.
    fn turnover(&self) {
        let drained = {
            let mut state = self.lock();
            state.waiting.retain(|waiter| !waiter.is_closed());
            let waiting = state.waiting.len();
            let holders: Vec<Arc<Use>> = state.holders.values().filter_map(Weak::upgrade).collect();
            let draining = holders.iter().filter(|held| held.lock().draining).count();
            let mut candidates: Vec<(u64, Arc<Use>)> = holders
                .into_iter()
                .filter_map(|held| {
                    let state = held.lock();
                    let last_use = (!state.draining).then_some(state.last_use);
                    drop(state);
                    last_use.map(|last_use| (last_use, held))
                })
                .collect();
            candidates.sort_by_key(|(last_use, _)| *last_use);
            let drained: Vec<Arc<Use>> = candidates
                .into_iter()
                .take(waiting.saturating_sub(draining))
                .map(|(_, held)| held)
                .collect();
            for held in &drained {
                held.lock().draining = true;
            }
            drained
        };
        for held in drained {
            held.detach();
        }
    }

    /// A spare, or else a place in the budget, waiting first come first
    /// served for one. One lock covers the spare and the place, so a group
    /// never waits while a spare is there for it.
    async fn acquire(self: &Arc<Self>) -> Result<Acquired, Error> {
        let granted = {
            let mut state = self.lock();
            if state.closed {
                return Err(Error::closed());
            }
            if let Some(refused) = &state.refused {
                return Err(refused.clone());
            }
            if let Some(spare) = state.spares.pop_front() {
                return Ok(Acquired::Spare(spare));
            }
            if state.live < self.options.max_workers {
                state.live += 1;
                return Ok(Acquired::Place(Place::new(self)));
            }
            let (grant, granted) = oneshot::channel();
            state.waiting.push_back(grant);
            granted
        };
        self.turnover();
        let mut wait = Waiting {
            granted: Some(granted),
            pool: self.clone(),
        };
        let granted = wait.granted.as_mut().expect("waiting");
        granted
            .await
            .map_err(|_| self.lock().refused.clone().unwrap_or_else(Error::closed))?;
        wait.granted = None;
        Ok(Acquired::Place(Place::new(self)))
    }

    // A place in the budget is free: it goes to the longest waiting group, or
    // else to a new spare. A spare that failed before any group took it frees
    // its place without starting another, so a start that keeps failing does
    // not loop.
    fn release(self: &Arc<Self>, refill: bool) {
        {
            let mut state = self.lock();
            while let Some(waiter) = state.waiting.pop_front() {
                if waiter.send(()).is_ok() {
                    return;
                }
            }
            state.live -= 1;
        }
        if refill {
            self.refill();
        }
    }

    fn refill(self: &Arc<Self>) {
        let wanted = self.options.spare;
        let count = {
            let mut state = self.lock();
            state.waiting.retain(|waiter| !waiter.is_closed());
            let mut count = 0;
            while !state.closed
                && state.refused.is_none()
                && state.spares.len() + state.spares_starting < wanted
                && state.live < self.options.max_workers
                && state.waiting.is_empty()
            {
                state.live += 1;
                state.spares_starting += 1;
                count += 1;
            }
            count
        };
        for _ in 0..count {
            let place = Place::new(self);
            {
                let mut state = self.lock();
                if state.refused.is_some() {
                    state.spares_starting -= 1;
                    continue;
                }
            }
            let worker = {
                let _runtime = self.runtime.enter();
                (self.start)()
            };
            let mut state = self.lock();
            state.spares_starting -= 1;
            // A group that began waiting while this spare started takes its
            // place, and a refusal takes it from every spare: dropping the
            // place grants it.
            state.waiting.retain(|waiter| !waiter.is_closed());
            if state.closed || state.refused.is_some() || !state.waiting.is_empty() {
                drop(state);
                worker.close();
                continue;
            }
            let id = state.next_spare;
            state.next_spare += 1;
            state.spares.push_back(Spare {
                id,
                worker: worker.clone(),
                place,
            });
            drop(state);
            self.watch_spare(id, worker);
        }
    }

    /// Drop the spare `id` if it fails, or is not ready in time, before a
    /// group takes it.
    fn watch_spare(self: &Arc<Self>, id: u64, worker: AnonRpcWorker) {
        let pool = Arc::downgrade(self);
        let ready_timeout = self.options.ready_timeout;
        self.runtime.spawn(async move {
            let ready = match ready_timeout {
                Some(deadline) => tokio::time::timeout(deadline, worker.ready())
                    .await
                    .unwrap_or_else(|_| Err(Error::closed())),
                None => worker.ready().await,
            };
            let Some(pool) = pool.upgrade() else { return };
            match ready {
                Ok(()) => return,
                Err(error) if error.is_hash_refusal() => pool.refuse(&error),
                Err(_) => {}
            }
            let spare = {
                let mut state = pool.lock();
                let at = state.spares.iter().position(|spare| spare.id == id);
                at.and_then(|at| state.spares.remove(at))
            };
            if let Some(spare) = spare {
                spare.worker.close();
                spare.place.free(false);
            }
        });
    }
}

/// One worker's place in a pool's budget, freed when dropped.
struct Place {
    pool: Option<Arc<Pool>>,
}

impl Place {
    fn new(pool: &Arc<Pool>) -> Place {
        Place {
            pool: Some(pool.clone()),
        }
    }

    fn free(mut self, refill: bool) {
        if let Some(pool) = self.pool.take() {
            pool.release(refill);
        }
    }
}

impl Drop for Place {
    fn drop(&mut self) {
        if let Some(pool) = self.pool.take() {
            pool.release(true);
        }
    }
}

/// A group's wait for a place. Dropped after the place was granted, it frees
/// the place.
struct Waiting {
    granted: Option<oneshot::Receiver<()>>,
    pool: Arc<Pool>,
}

impl Drop for Waiting {
    fn drop(&mut self) {
        if let Some(mut granted) = self.granted.take() {
            granted.close();
            if granted.try_recv().is_ok() {
                Place::new(&self.pool).free(true);
            }
        }
    }
}
