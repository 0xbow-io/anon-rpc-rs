use std::future::Future;
use std::panic::AssertUnwindSafe;
use std::pin::pin;
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Wake, Waker};

use super::trace::Event;
use super::{Inner, STEPS_MAX, SimError, State, sim_canary};
use crate::bounds::{HOST_TASKS_MAX, TASKS_MAX};
use crate::seam::{Bound, BoxFuture, NetError};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum TaskKey {
    Main,
    Task { slot: u32, generation: u64 },
}

pub(super) struct SimTask {
    generation: u64,
    host: bool,
    future: Option<BoxFuture<()>>,
}

struct SimWaker {
    inner: Weak<Inner>,
    key: TaskKey,
}

impl Wake for SimWaker {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        if let Some(inner) = self.inner.upgrade() {
            inner.wakes.send(self.key).unwrap_or(());
        }
    }
}

fn waker(inner: &Arc<Inner>, key: TaskKey) -> Waker {
    Waker::from(Arc::new(SimWaker {
        inner: Arc::downgrade(inner),
        key,
    }))
}

fn index(slot: u32) -> usize {
    usize::try_from(slot).unwrap_or(usize::MAX)
}

pub(super) fn spawn(inner: &Arc<Inner>, task: BoxFuture<()>, host: bool) -> Result<(), NetError> {
    let key = inner.state.with(|state| state.adopt(task, host))?;
    inner.wakes.send(key).unwrap_or(());
    Ok(())
}

impl State {
    fn adopt(&mut self, task: BoxFuture<()>, host: bool) -> Result<TaskKey, NetError> {
        let live = self.tasks.iter().filter(|slot| slot.is_some()).count();
        if u32::try_from(live).map_or(true, |live| live >= TASKS_MAX) {
            return Err(NetError::Full(Bound::Tasks));
        }
        let hosted = self.tasks.iter().flatten().filter(|task| task.host).count();
        if host && u32::try_from(hosted).map_or(true, |hosted| hosted >= HOST_TASKS_MAX) {
            return Err(NetError::Full(Bound::HostTasks));
        }
        let slot = self.free.pop().unwrap_or_else(|| {
            self.tasks.push(None);
            u32::try_from(self.tasks.len() - 1).unwrap_or(u32::MAX)
        });
        self.generation += 1;
        let generation = self.generation;
        let place = self.tasks.get_mut(index(slot));
        assert!(place.as_ref().is_some_and(|place| place.is_none()));
        if let Some(place) = place {
            *place = Some(SimTask {
                generation,
                host,
                future: Some(task),
            });
        }
        self.record(&Event::Spawn { slot });
        Ok(TaskKey::Task { slot, generation })
    }

    fn take_task(&mut self, slot: u32, generation: u64) -> Option<BoxFuture<()>> {
        let task = self.tasks.get_mut(index(slot))?.as_mut()?;
        if task.generation != generation {
            return None;
        }
        let future = task.future.take();
        assert!(future.is_some(), "a task is polled by one caller at a time");
        self.record(&Event::Poll { slot: Some(slot) });
        future
    }

    fn put_back(&mut self, slot: u32, future: BoxFuture<()>) {
        let task = self.tasks.get_mut(index(slot)).and_then(Option::as_mut);
        if let Some(task) = task {
            task.future = Some(future);
        }
    }

    fn stop_every_task(&mut self) -> Vec<Option<SimTask>> {
        self.free.clear();
        std::mem::take(&mut self.tasks)
    }

    fn retire(&mut self, slot: u32) {
        if let Some(place) = self.tasks.get_mut(index(slot)) {
            *place = None;
            self.free.push(slot);
        }
    }

    pub(super) fn defer_heavy(&mut self, waker: &Waker) -> Poll<()> {
        let full = self.heavy_deferred.len() >= index(TASKS_MAX);
        if full || !self.rng.roll(self.heavy_per_mille) {
            return Poll::Ready(());
        }
        self.heavy_deferrals = self.heavy_deferrals.saturating_add(1);
        self.record(&Event::HeavyDeferred);
        self.heavy_deferred.push(waker.clone());
        Poll::Pending
    }

    fn resume_heavy(&mut self) -> Vec<Waker> {
        let resumed = std::mem::take(&mut self.heavy_deferred);
        if sim_canary!(self, "heavy-step-never-resumes") {
            drop(resumed);
            return Vec::new();
        }
        resumed
    }

    fn pick(&mut self, ready: &mut std::collections::BTreeSet<TaskKey>) -> Option<TaskKey> {
        let count = u64::try_from(ready.len()).ok().filter(|&count| count > 0)?;
        let at = usize::try_from(self.rng.below(count)).ok()?;
        let key = ready.iter().nth(at).copied()?;
        ready.remove(&key);
        Some(key)
    }
}

fn poll_task(inner: &Arc<Inner>, slot: u32, generation: u64) {
    let Some(mut future) = inner.state.with(|state| state.take_task(slot, generation)) else {
        return;
    };
    let waker = waker(inner, TaskKey::Task { slot, generation });
    let mut context = Context::from_waker(&waker);
    let polled = std::panic::catch_unwind(AssertUnwindSafe(|| future.as_mut().poll(&mut context)));
    if matches!(polled, Ok(Poll::Pending)) {
        inner.state.with(|state| state.put_back(slot, future));
        return;
    }
    let ends_the_loop = polled.is_err()
        && inner
            .state
            .with(|state| sim_canary!(state, "panic-ends-the-loop"));
    inner.state.with(|state| state.retire(slot));
    drop(future);
    if ends_the_loop {
        let stopped = inner.state.with(State::stop_every_task);
        drop(stopped);
    }
}

pub(super) fn block_on<F: Future>(inner: &Arc<Inner>, future: F) -> Result<F::Output, SimError> {
    let mut future = pin!(future);
    let main = waker(inner, TaskKey::Main);
    let mut context = Context::from_waker(&main);
    inner.wakes.send(TaskKey::Main).unwrap_or(());
    for _ in 0..STEPS_MAX {
        let resumed = inner.state.with(State::resume_heavy);
        for waker in resumed {
            waker.wake();
        }
        let picked = inner
            .state
            .with(|state| inner.ready.with(|ready| state.pick(ready.gather())));
        match picked {
            Some(TaskKey::Main) => {
                inner
                    .state
                    .with(|state| state.record(&Event::Poll { slot: None }));
                if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
                    return Ok(output);
                }
            }
            Some(TaskKey::Task { slot, generation }) => poll_task(inner, slot, generation),
            None => {
                if !inner.state.with(State::advance) {
                    let now_ms = inner.state.with(|state| state.now_ms);
                    return Err(SimError::Stalled { now_ms });
                }
            }
        }
    }
    Err(SimError::StepsExhausted)
}
