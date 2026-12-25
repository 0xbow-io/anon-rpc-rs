#![expect(
    clippy::disallowed_methods,
    reason = "a turn belongs to the loop thread that runs it: the thread-local names the loop whose share of heavy steps a poll on this thread takes, and a poll on any other thread takes none"
)]

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::task::{Context, Poll, Waker};

use crate::bounds::{HEAVY_STEPS_PER_TURN_MAX, TASKS_MAX};

const NO_LOOP: usize = 0;

struct Turn {
    runtime: Cell<usize>,
    granted: Cell<u32>,
    admitted: RefCell<Vec<Waker>>,
    deferred: RefCell<VecDeque<Waker>>,
}

thread_local! {
    static TURN: Turn = const {
        Turn {
            runtime: Cell::new(NO_LOOP),
            granted: Cell::new(0),
            admitted: RefCell::new(Vec::new()),
            deferred: RefCell::new(VecDeque::new()),
        }
    };
}

fn bound(count: u32) -> usize {
    usize::try_from(count).unwrap_or(usize::MAX)
}

pub(super) fn enter(runtime: usize) {
    let entered = TURN.try_with(|turn| turn.runtime.replace(runtime) == NO_LOOP);
    assert!(entered.unwrap_or(false), "the loop thread runs one loop");
}

pub(super) fn on_loop() -> bool {
    TURN.try_with(|turn| turn.runtime.get() != NO_LOOP)
        .unwrap_or(false)
}

pub(super) fn leave() {
    let left = TURN.try_with(|turn| {
        turn.runtime.set(NO_LOOP);
        drop(turn.admitted.take());
        drop(turn.deferred.take());
    });
    left.unwrap_or(());
}

pub(super) fn poll_heavy(runtime: usize, cx: &Context<'_>) -> Poll<()> {
    TURN.try_with(|turn| {
        if turn.runtime.get() != runtime {
            return Poll::Ready(());
        }
        let mut admitted = turn.admitted.borrow_mut();
        if let Some(at) = admitted.iter().position(|kept| kept.will_wake(cx.waker())) {
            drop(admitted.swap_remove(at));
            turn.granted.set(turn.granted.get().saturating_add(1));
            return Poll::Ready(());
        }
        let mut deferred = turn.deferred.borrow_mut();
        let taken = turn
            .granted
            .get()
            .saturating_add(u32::try_from(admitted.len()).unwrap_or(u32::MAX));
        let has_share = taken < HEAVY_STEPS_PER_TURN_MAX;
        if (has_share && deferred.is_empty()) || deferred.len() >= bound(TASKS_MAX) {
            turn.granted.set(turn.granted.get().saturating_add(1));
            return Poll::Ready(());
        }
        if !deferred.iter().any(|kept| kept.will_wake(cx.waker())) {
            deferred.push_back(cx.waker().clone());
        }
        Poll::Pending
    })
    .unwrap_or(Poll::Ready(()))
}

pub(super) fn next() -> bool {
    TURN.try_with(|turn| {
        turn.granted.set(0);
        let mut admitted = turn.admitted.borrow_mut();
        admitted.clear();
        let mut deferred = turn.deferred.borrow_mut();
        // Bound: at most HEAVY_STEPS_PER_TURN_MAX wakers move a turn.
        for _ in 0..HEAVY_STEPS_PER_TURN_MAX {
            let Some(waker) = deferred.pop_front() else {
                break;
            };
            admitted.push(waker);
        }
        for waker in admitted.iter() {
            waker.wake_by_ref();
        }
        !admitted.is_empty()
    })
    .unwrap_or(false)
}
