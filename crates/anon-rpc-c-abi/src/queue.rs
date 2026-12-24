use std::{
    sync::Arc,
    task::{Context, Poll, Waker},
    thread,
    time::{Duration, Instant},
};

use anon_rpc::ErrorCode;
use channel::mpsc;

use crate::{
    error::{AbiError, Failure},
    executor::{Parker, on_a_loop},
    handles,
    operation::Lease,
};

#[cfg(test)]
thread_local! {
    pub(crate) static CANARY: std::cell::Cell<Option<&'static str>> =
        const { std::cell::Cell::new(None) };
}

#[cfg(test)]
fn canary(name: &str) -> bool {
    CANARY.get() == Some(name)
}

#[cfg(not(test))]
fn canary(_: &str) -> bool {
    false
}

pub(crate) const QUEUE_PENDING_MAX: u32 = 4096;
const QUEUE_CAPACITY: u32 = QUEUE_PENDING_MAX + 1;

enum Posted {
    Done(u64),
    Closed,
}

fn post(sender: &mpsc::Sender<Posted>, posted: Posted) {
    let mut posted = Some(posted);
    let sent = sender.try_send(&mut posted);
    assert!(
        sent.is_ready(),
        "a queue reserves a place for each ticket and for its close"
    );
}

pub(crate) struct Ticket {
    sender: mpsc::Sender<Posted>,
    token: u64,
}

impl Drop for Ticket {
    fn drop(&mut self) {
        post(&self.sender, Posted::Done(self.token));
    }
}

fn closed() -> AbiError {
    AbiError::new(ErrorCode::Closed, "the completion queue is closed")
}

pub(crate) struct Queue {
    sender: mpsc::Sender<Posted>,
    receiver: Option<mpsc::Receiver<Posted>>,
    pending: u32,
    closed: bool,
}

struct Claim {
    receiver: mpsc::Receiver<Posted>,
    closed: bool,
}

impl Queue {
    pub(crate) fn new() -> Self {
        let (sender, receiver) = mpsc::channel(QUEUE_CAPACITY);
        Self {
            sender,
            receiver: Some(receiver),
            pending: 0,
            closed: false,
        }
    }

    pub(crate) fn ticket(&mut self, token: u64) -> Result<Ticket, AbiError> {
        if self.closed {
            return Err(closed());
        }
        if self.pending == QUEUE_PENDING_MAX {
            return Err(AbiError::new(
                ErrorCode::QueueFull,
                format!("more than {QUEUE_PENDING_MAX} completions are pending on one queue"),
            ));
        }
        self.pending += 1;
        Ok(Ticket {
            sender: self.sender.clone(),
            token,
        })
    }

    pub(crate) fn close(&mut self) {
        if !self.closed {
            self.closed = true;
            post(&self.sender, Posted::Closed);
        }
    }

    fn claim(&mut self) -> Result<Claim, AbiError> {
        let receiver = self
            .receiver
            .take()
            .ok_or_else(|| AbiError::unsupported("one thread at a time waits on a queue"))?;
        Ok(Claim {
            receiver,
            closed: self.closed,
        })
    }

    fn give_back(&mut self, held: Held) {
        assert!(
            held.received <= self.pending,
            "a queue receives only the tokens of its tickets"
        );
        self.pending -= held.received;
        self.receiver = Some(held.receiver);
    }
}

impl Drop for Queue {
    fn drop(&mut self) {
        self.close();
    }
}

struct Held {
    receiver: mpsc::Receiver<Posted>,
    received: u32,
}

fn give_back(object: &mut handles::Object, held: Held) -> Option<()> {
    handles::queue(object).map(|queue| queue.give_back(held))
}

enum Next {
    Token(u64),
    Closed,
    Ended,
    Empty,
}

fn next(receiver: &mut mpsc::Receiver<Posted>, context: &mut Context<'_>) -> Next {
    match receiver.poll_recv(context) {
        Poll::Ready(Some(Posted::Done(token))) => Next::Token(token),
        Poll::Ready(Some(Posted::Closed)) => Next::Closed,
        Poll::Ready(None) => Next::Ended,
        Poll::Pending => Next::Empty,
    }
}

pub(crate) fn wait(handle: u64, tokens: &mut [u64], timeout_ms: u32) -> Result<usize, Failure> {
    assert!(
        !on_a_loop(),
        "a queue's waiter never runs on a loop that posts to it"
    );
    let claim = handles::with(handle, |object| handles::queue(object).map(Queue::claim))??;
    let mut lease = Lease {
        handle,
        held: Some(Held {
            receiver: claim.receiver,
            received: 0,
        }),
        restore: give_back,
    };
    let held = lease.held().ok_or(Failure::InvalidHandle)?;
    let deadline = Instant::now() + Duration::from_millis(timeout_ms.into());
    let waker = Waker::from(Arc::new(Parker(thread::current())));
    let mut context = Context::from_waker(&waker);
    let mut ended = claim.closed;
    let mut count = 0;
    // Bound: each pass fills one of the caller's slots, takes the queue's one close, or parks
    // once until a post or the deadline; the loop ends when the slots are full, the queue
    // ends, or the deadline passes.
    while let Some(slot) = tokens.get_mut(count) {
        match next(&mut held.receiver, &mut context) {
            Next::Token(token) => {
                *slot = token;
                count += 1;
                held.received += 1;
            }
            Next::Closed if !canary("queue-close-hides-later-tokens") => ended = true,
            Next::Closed | Next::Ended => {
                ended = true;
                break;
            }
            Next::Empty => {
                let left = deadline.saturating_duration_since(Instant::now());
                if count > 0 || ended || left.is_zero() {
                    break;
                }
                thread::park_timeout(left);
            }
        }
    }
    drop(lease);
    if count == 0 && ended {
        return Err(closed().into());
    }
    Ok(count)
}
