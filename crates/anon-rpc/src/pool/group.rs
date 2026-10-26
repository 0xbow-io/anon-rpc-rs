//! A pool's isolation groups and the use each makes of a replacing worker.

#[allow(clippy::wildcard_imports)]
use super::*;

/// One isolation group of a pool: a dedicated replacing worker, made when
/// the group first needs a worker and dropped when it idles out or is
/// drained.
pub(crate) struct Group {
    key: String,
    pool: Arc<Pool>,
    idle_close: Option<Duration>,
    state: Mutex<GroupState>,
}

impl Group {
    pub(super) fn new(key: &str, pool: Arc<Pool>, idle_close: Option<Duration>) -> Self {
        Self {
            key: key.to_owned(),
            pool,
            idle_close,
            state: Mutex::default(),
        }
    }
}

#[derive(Default)]
struct GroupState {
    current: Option<Arc<Use>>,
    closed: bool,
    /// Advances at each use, so an idle timer knows it is stale.
    uses: u64,
    /// The idle timer, aborted when the group is used or closed.
    idle: Option<tokio::task::AbortHandle>,
}

/// One replacing worker's use by a group: the calls pending on it, the
/// response bodies still being read from it, and when the last call began. A
/// drained use stops taking calls and closes once nothing is pending, or
/// `call_timeout` after it was drained.
pub(crate) struct Use {
    replacing: Replacing,
    group: Weak<Group>,
    call_timeout: Option<Duration>,
    runtime: tokio::runtime::Handle,
    state: Mutex<UseState>,
}

#[derive(Default)]
pub(super) struct UseState {
    busy: usize,
    reading: usize,
    /// When the last call began; the pool's turnover drains the least
    /// recently used first.
    pub(super) last_use: u64,
    /// Marked by the pool's turnover: no new calls, and close once idle.
    pub(super) draining: bool,
    closed: bool,
    /// The drain deadline, aborted when the use closes first.
    deadline: Option<tokio::task::AbortHandle>,
}

impl Use {
    pub(super) fn lock(&self) -> std::sync::MutexGuard<'_, UseState> {
        self.state.lock().expect("use lock")
    }

    /// Take a drained use from its group, so that the group's later calls go
    /// to another worker, and close the use once nothing is pending or at its
    /// deadline.
    pub(super) fn detach(self: &Arc<Self>) {
        let idle = {
            let group = self.group.upgrade();
            let mut group = group
                .as_ref()
                .map(|group| group.state.lock().expect("group lock"));
            let state = self.lock();
            let idle = state.busy == 0 && state.reading == 0;
            drop(state);
            if let Some(group) = group.as_mut()
                && group
                    .current
                    .as_ref()
                    .is_some_and(|current| Arc::ptr_eq(current, self))
            {
                group.current = None;
                group.uses += 1;
                if let Some(timer) = group.idle.take() {
                    timer.abort();
                }
            }
            idle
        };
        if idle {
            self.close();
        } else if let Some(deadline) = self.call_timeout {
            let held = Arc::downgrade(self);
            let timer = self.runtime.spawn(async move {
                tokio::time::sleep(deadline).await;
                if let Some(held) = held.upgrade() {
                    held.close();
                }
            });
            let mut state = self.lock();
            if state.closed {
                timer.abort();
            } else {
                state.deadline = Some(timer.abort_handle());
            }
        }
    }

    /// Close a drained use once nothing is pending on it.
    fn settle(&self, state: std::sync::MutexGuard<'_, UseState>) {
        let done = state.draining && state.busy == 0 && state.reading == 0;
        drop(state);
        if done {
            self.close();
        }
    }

    fn close(&self) {
        let deadline = {
            let mut state = self.lock();
            state.closed = true;
            state.deadline.take()
        };
        if let Some(deadline) = deadline {
            deadline.abort();
        }
        self.replacing.close();
    }
}

/// A response body still being read from a use.
struct Reading {
    held: Arc<Use>,
}

impl Reading {
    fn new(held: Arc<Use>) -> Reading {
        held.lock().reading += 1;
        Reading { held }
    }
}

impl Drop for Reading {
    fn drop(&mut self) {
        let mut state = self.held.lock();
        state.reading -= 1;
        self.held.settle(state);
    }
}

impl Group {
    pub(crate) fn ready(self: &Arc<Self>) -> BoxFuture<'_, Result<(), Error>> {
        Box::pin(async move {
            let (replacing, _busy) = self.begin()?;
            replacing.ready().await
        })
    }

    pub(crate) fn fetch(
        self: &Arc<Self>,
        request: Request<Body>,
    ) -> BoxFuture<'_, Result<Response<Body>, Error>> {
        Box::pin(async move {
            let (replacing, busy) = self.begin()?;
            let response = replacing.fetch(request).await?;
            // Counted before the call stops being pending, so a drained use
            // never closes between the two.
            let reading = Reading::new(busy.held.clone());
            drop(busy);
            Ok(response.map(|body| body.holding(reading)))
        })
    }

    /// Close the group's worker and free its place; later calls fail with
    /// `closed`.
    pub(crate) fn close(self: &Arc<Self>) {
        let current = {
            let mut state = self.state.lock().expect("group lock");
            if state.closed {
                return;
            }
            state.closed = true;
            state.uses += 1;
            if let Some(idle) = state.idle.take() {
                idle.abort();
            }
            state.current.take()
        };
        if let Some(current) = current {
            current.close();
        }
        let drained: Vec<Arc<Use>> = {
            let mut pool = self.pool.lock();
            if pool
                .groups
                .get(&self.key)
                .is_some_and(|group| Arc::ptr_eq(group, self))
            {
                pool.groups.remove(&self.key);
            }
            pool.holders.values().filter_map(Weak::upgrade).collect()
        };
        // A drained worker of the group closes with it.
        for held in drained {
            if held
                .group
                .upgrade()
                .is_some_and(|group| Arc::ptr_eq(&group, self))
            {
                held.close();
            }
        }
    }

    /// The group's replacing worker, counted busy until the guard drops.
    fn begin(self: &Arc<Self>) -> Result<(Replacing, Busy), Error> {
        let mut state = self.state.lock().expect("group lock");
        if state.closed {
            return Err(Error::closed());
        }
        state.uses += 1;
        if let Some(idle) = state.idle.take() {
            idle.abort();
        }
        // A use marked for draining takes no new call, even before it is
        // detached: the call starts the group's next worker. The mark is read
        // under the same lock that counts the call, so a use cannot be marked
        // and closed in between.
        let held = loop {
            let held = state
                .current
                .get_or_insert_with(|| {
                    Arc::new_cyclic(|weak| Use {
                        replacing: self.pool.replacing(weak.clone()),
                        group: Arc::downgrade(self),
                        call_timeout: self.pool.options.call_timeout,
                        runtime: self.pool.runtime.clone(),
                        state: Mutex::default(),
                    })
                })
                .clone();
            let mut used = held.lock();
            if used.draining {
                drop(used);
                state.current = None;
                continue;
            }
            used.busy += 1;
            used.last_use = self.pool.clock.fetch_add(1, Ordering::Relaxed) + 1;
            drop(used);
            break held;
        };
        Ok((
            held.replacing.clone(),
            Busy {
                group: self.clone(),
                held,
            },
        ))
    }
}

/// A call or `ready` pending on a group's use.
struct Busy {
    group: Arc<Group>,
    held: Arc<Use>,
}

impl Drop for Busy {
    fn drop(&mut self) {
        let mut state = self.group.state.lock().expect("group lock");
        let mut used = self.held.lock();
        used.busy -= 1;
        if used.busy > 0 {
            return;
        }
        if used.draining {
            drop(state);
            self.held.settle(used);
            return;
        }
        drop(used);
        let Some(idle_close) = self.group.idle_close else {
            return;
        };
        if state.closed {
            return;
        }
        let uses = state.uses;
        let group: Weak<Group> = Arc::downgrade(&self.group);
        let timer = self.group.pool.runtime.spawn(async move {
            tokio::time::sleep(idle_close).await;
            let Some(group) = group.upgrade() else { return };
            let current = {
                let mut state = group.state.lock().expect("group lock");
                if state.uses != uses
                    || state
                        .current
                        .as_ref()
                        .is_some_and(|held| held.lock().busy > 0)
                {
                    return;
                }
                state.current.take()
            };
            if let Some(current) = current {
                current.close();
            }
        });
        state.idle = Some(timer.abort_handle());
    }
}
