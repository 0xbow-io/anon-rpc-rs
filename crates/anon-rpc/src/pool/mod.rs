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
    replacing::{BoxFuture, Replacing, ReplacingOptions, Start},
};

mod group;

pub(crate) use group::{Group, Use};

#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct WorkerPoolOptions {
    pub max_workers: usize,
    pub spare: usize,
    pub idle_close: Option<Duration>,
    pub call_timeout: Option<Duration>,
    pub ready_timeout: Option<Duration>,
}

impl WorkerPoolOptions {
    pub fn new(max_workers: usize) -> Self {
        Self {
            max_workers,
            spare: 0,
            idle_close: None,
            call_timeout: None,
            ready_timeout: None,
        }
    }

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
    state: Mutex<PoolState>,
    clock: AtomicU64,
}

#[derive(Default)]
struct PoolState {
    groups: HashMap<String, Arc<Group>>,
    spares: VecDeque<Spare>,
    spares_starting: usize,
    waiting: VecDeque<oneshot::Sender<()>>,
    live: usize,
    next_spare: u64,
    holders: HashMap<u64, Weak<Use>>,
    next_holder: u64,
    closed: bool,
}

struct Spare {
    id: u64,
    worker: AnonRpcWorker,
    place: Place,
}

enum Acquired {
    Spare(Spare),
    Place(Place),
}

impl WorkerPool {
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

    pub fn group(&self, key: &str) -> Result<AnonRpcWorker, Error> {
        self.group_in(key, self.handle.pool.options.idle_close)
    }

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

    pub fn close(&self) {
        self.handle.pool.close();
    }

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

    fn replacing(self: &Arc<Self>, held: Weak<Use>) -> Replacing {
        let pool = Arc::downgrade(self);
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
        Replacing::new(start, options, self.runtime.clone())
    }

    async fn start(
        self: Arc<Self>,
        lifetime: CancellationToken,
        held: Weak<Use>,
    ) -> Result<AnonRpcWorker, Error> {
        if lifetime.is_cancelled() {
            return Err(Error::closed());
        }
        let (spare, place) = match self.acquire().await? {
            Acquired::Spare(Spare { worker, place, .. }) => (Some(worker), place),
            Acquired::Place(place) => (None, place),
        };
        let holder = {
            let mut state = self.lock();
            if state.closed || lifetime.is_cancelled() {
                drop(state);
                if let Some(spare) = spare {
                    spare.close();
                }
                return Err(Error::closed());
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
        self.turnover();
        Ok(worker)
    }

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

    async fn acquire(self: &Arc<Self>) -> Result<Acquired, Error> {
        let granted = {
            let mut state = self.lock();
            if state.closed {
                return Err(Error::closed());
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
        granted.await.map_err(|_| Error::closed())?;
        wait.granted = None;
        Ok(Acquired::Place(Place::new(self)))
    }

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
            let worker = {
                let _runtime = self.runtime.enter();
                (self.start)()
            };
            let mut state = self.lock();
            state.spares_starting -= 1;
            state.waiting.retain(|waiter| !waiter.is_closed());
            if state.closed || !state.waiting.is_empty() {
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
            if ready.is_ok() {
                return;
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
