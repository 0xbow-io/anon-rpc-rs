use std::collections::BTreeMap;
use std::future::{Future, poll_fn};
use std::pin::{Pin, pin};
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Wake, Waker};

use super::Inner;

pub const DRIVERS_MAX: u32 = 64;
pub const TURN_EDGES_MAX: usize = 64;
const TURN_WAITS_MAX: usize = super::STEPS_MAX as usize / TURN_EDGES_MAX + 1;

pub(super) const LOOP_HOME: u32 = 0;

#[derive(Default)]
struct HomeState {
    pending: Vec<Waker>,
    turner: Option<Waker>,
    told: bool,
    pending_most: usize,
    closed: bool,
}

#[derive(Default)]
pub(super) struct Homes {
    by_id: BTreeMap<u32, HomeState>,
    current: u32,
    canary: Option<&'static str>,
}

#[derive(Clone)]
pub struct SimDriver {
    inner: Arc<Inner>,
    id: u32,
}

struct Routed {
    inner: Weak<Inner>,
    home: u32,
    waker: Waker,
}

impl Wake for Routed {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        let Some(inner) = self.inner.upgrade() else {
            return;
        };
        let woken = inner
            .homes
            .try_with(|homes| homes.defer(self.home, &self.waker))
            .unwrap_or_else(|| [Some(self.waker.clone()), None]);
        for waker in woken.into_iter().flatten() {
            waker.wake();
        }
    }
}

impl Homes {
    pub(super) fn arm(&mut self, canary: Option<&'static str>) {
        self.canary = canary;
    }

    fn armed(&self, name: &str) -> bool {
        self.canary == Some(name)
    }

    fn open(&mut self) -> Option<u32> {
        let count = u32::try_from(self.by_id.len()).ok()?;
        if count >= DRIVERS_MAX {
            return None;
        }
        let id = count + 1;
        self.by_id.insert(id, HomeState::default());
        Some(id)
    }

    fn defer(&mut self, home: u32, waker: &Waker) -> [Option<Waker>; 2] {
        let strand = self.armed("driver-close-strands-wakers");
        let Some(state) = self
            .by_id
            .get_mut(&home)
            .filter(|state| strand || !state.closed)
        else {
            return [Some(waker.clone()), None];
        };
        assert!(
            state.pending.len() < super::STEPS_MAX as usize,
            "a home holds one waker for each wake"
        );
        let edge = state.pending.is_empty();
        state.pending.push(waker.clone());
        state.pending_most = state.pending_most.max(state.pending.len());
        if !edge {
            return [None, None];
        }
        state.told = true;
        [None, state.turner.take()]
    }
}

impl Homes {
    fn take(&mut self, id: u32, context: &Context<'_>) -> Option<Vec<Waker>> {
        let drop_last = self.armed("turn-drops-an-edge");
        let one_batch = self.armed("turn-leaves-edges");
        let state = self.by_id.get_mut(&id)?;
        if state.closed {
            return Some(Vec::new());
        }
        if !state.told {
            state.turner = Some(context.waker().clone());
            return None;
        }
        state.told = false;
        let mut woken = Vec::new();
        // Bound: each wait takes up to TURN_EDGES_MAX, and a home holds fewer than STEPS_MAX.
        for _ in 0..TURN_WAITS_MAX {
            let batch = state.pending.len().min(TURN_EDGES_MAX);
            woken.extend(state.pending.drain(..batch));
            if batch < TURN_EDGES_MAX || one_batch {
                break;
            }
        }
        if !state.pending.is_empty() && !one_batch {
            state.told = true;
        }
        if drop_last && woken.len() > 1 {
            woken.pop();
        }
        Some(woken)
    }
}

pub(super) fn route(inner: &Arc<Inner>, waker: &Waker) -> Waker {
    let home = inner.homes.with(|homes| homes.current);
    if home == LOOP_HOME {
        return waker.clone();
    }
    Waker::from(Arc::new(Routed {
        inner: Arc::downgrade(inner),
        home,
        waker: waker.clone(),
    }))
}

pub(super) fn open(inner: &Arc<Inner>) -> Option<SimDriver> {
    let id = inner.homes.with(Homes::open)?;
    Some(SimDriver {
        inner: Arc::clone(inner),
        id,
    })
}

impl SimDriver {
    pub fn poll_in<F: Future>(
        &self,
        future: Pin<&mut F>,
        context: &mut Context<'_>,
    ) -> Poll<F::Output> {
        let previous = self.inner.homes.with(|homes| {
            let open = homes.by_id.get(&self.id).is_some_and(|state| !state.closed);
            let home = if open { self.id } else { LOOP_HOME };
            std::mem::replace(&mut homes.current, home)
        });
        let polled = future.poll(context);
        self.inner.homes.with(|homes| homes.current = previous);
        polled
    }

    pub async fn enter<F: Future>(&self, future: F) -> F::Output {
        let mut future = pin!(future);
        poll_fn(|context| self.poll_in(future.as_mut(), context)).await
    }

    pub async fn turned(&self) -> usize {
        poll_fn(|context| {
            let Some(woken) = self.inner.homes.with(|homes| homes.take(self.id, context)) else {
                return Poll::Pending;
            };
            let count = woken.len();
            for waker in woken {
                waker.wake();
            }
            Poll::Ready(count)
        })
        .await
    }

    pub fn pending_most(&self) -> usize {
        self.inner.homes.with(|homes| {
            homes
                .by_id
                .get(&self.id)
                .map_or(0, |state| state.pending_most)
        })
    }

    pub fn close(&self) {
        let woken = self.inner.homes.with(|homes| {
            let strand = homes.armed("driver-close-strands-wakers");
            let state = homes.by_id.get_mut(&self.id)?;
            state.closed = true;
            let mut woken = if strand {
                Vec::new()
            } else {
                std::mem::take(&mut state.pending)
            };
            woken.extend(state.turner.take());
            Some(woken)
        });
        for waker in woken.into_iter().flatten() {
            waker.wake();
        }
    }

    pub fn is_closed(&self) -> bool {
        self.inner
            .homes
            .with(|homes| homes.by_id.get(&self.id).is_none_or(|state| state.closed))
    }
}
