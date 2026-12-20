use std::collections::VecDeque;
use std::fmt;
use std::future::poll_fn;
use std::task::{Context, Poll, Waker};

use crate::sync::{Arc, Lock, register};

pub const SENDERS_MAX: u32 = 1 << 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Closed;

impl fmt::Display for Closed {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("the mpsc receiver dropped")
    }
}

impl std::error::Error for Closed {}

#[must_use]
pub fn channel<T>(capacity: u32) -> (Sender<T>, Receiver<T>) {
    assert!(capacity > 0, "a queue holds at least one value");
    let shared = Arc::new(Lock::new(State {
        queue: VecDeque::with_capacity(capacity as usize),
        capacity,
        senders: 1,
        next_sender: 1,
        receiver_alive: true,
        receiver_waker: None,
        waiting: Vec::new(),
    }));
    (
        Sender {
            shared: Arc::clone(&shared),
            id: 0,
        },
        Receiver {
            shared,
            waking: Vec::new(),
        },
    )
}

struct State<T> {
    queue: VecDeque<T>,
    capacity: u32,
    senders: u32,
    next_sender: u64,
    receiver_alive: bool,
    receiver_waker: Option<Waker>,
    waiting: Vec<(u64, Waker)>,
}

impl<T> State<T> {
    fn full(&self) -> bool {
        assert!(self.queue.len() <= self.capacity as usize);
        self.queue.len() == self.capacity as usize
    }

    fn wait(&mut self, id: u64, waker: &Waker) {
        match self.waiting.iter_mut().find(|(waiting, _)| *waiting == id) {
            Some((_, kept)) => kept.clone_from(waker),
            None => self.waiting.push((id, waker.clone())),
        }
        assert!(self.waiting.len() <= self.senders as usize);
    }
}

pub struct Sender<T> {
    shared: Arc<Lock<State<T>>>,
    id: u64,
}

impl<T> fmt::Debug for Sender<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("Sender").finish_non_exhaustive()
    }
}

impl<T> Clone for Sender<T> {
    fn clone(&self) -> Self {
        let id = {
            let mut state = self.shared.hold();
            assert!(
                state.senders < SENDERS_MAX,
                "a queue has at most SENDERS_MAX senders"
            );
            state.senders += 1;
            let id = state.next_sender;
            state.next_sender += 1;
            id
        };
        Self {
            shared: Arc::clone(&self.shared),
            id,
        }
    }
}

impl<T> Sender<T> {
    pub async fn send(&self, value: T) -> Result<(), Closed> {
        let mut value = Some(value);
        poll_fn(|context| self.poll_send(&mut value, context)).await
    }

    pub fn poll_send(
        &self,
        value: &mut Option<T>,
        context: &mut Context<'_>,
    ) -> Poll<Result<(), Closed>> {
        let waker = {
            let mut state = self.shared.hold();
            if !state.receiver_alive {
                return Poll::Ready(Err(Closed));
            }
            if state.full() {
                state.wait(self.id, context.waker());
                return Poll::Pending;
            }
            assert!(
                state.waiting.is_empty(),
                "only a full queue keeps waiting senders"
            );
            let Some(value) = value.take() else {
                return Poll::Ready(Ok(()));
            };
            assert!(
                state.queue.len() < state.capacity as usize,
                "a send queues only into room"
            );
            state.queue.push_back(value);
            assert!(!state.queue.is_empty());
            state.receiver_waker.take()
        };
        if let Some(waker) = waker {
            waker.wake();
        }
        Poll::Ready(Ok(()))
    }
}

impl<T> Drop for Sender<T> {
    fn drop(&mut self) {
        let waker = {
            let mut state = self.shared.hold();
            assert!(state.senders > 0, "a dropping sender is alive");
            state.senders -= 1;
            state.waiting.retain(|(waiting, _)| *waiting != self.id);
            if state.senders == 0 {
                state.receiver_waker.take()
            } else {
                None
            }
        };
        if let Some(waker) = waker {
            waker.wake();
        }
    }
}

pub struct Receiver<T> {
    shared: Arc<Lock<State<T>>>,
    waking: Vec<(u64, Waker)>,
}

impl<T> fmt::Debug for Receiver<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("Receiver").finish_non_exhaustive()
    }
}

impl<T> Receiver<T> {
    pub async fn recv(&mut self) -> Option<T> {
        poll_fn(|context| self.poll_recv(context)).await
    }

    pub fn poll_recv(&mut self, context: &mut Context<'_>) -> Poll<Option<T>> {
        assert!(self.waking.is_empty(), "each receive wakes all it took");
        let value = {
            let mut state = self.shared.hold();
            match state.queue.pop_front() {
                Some(value) => {
                    std::mem::swap(&mut state.waiting, &mut self.waking);
                    value
                }
                None if state.senders == 0 => return Poll::Ready(None),
                None => {
                    register(&mut state.receiver_waker, context.waker());
                    return Poll::Pending;
                }
            }
        };
        for (_, waker) in self.waking.drain(..) {
            waker.wake();
        }
        Poll::Ready(Some(value))
    }
}

impl<T> Drop for Receiver<T> {
    fn drop(&mut self) {
        let (queued, waiting) = {
            let mut state = self.shared.hold();
            state.receiver_alive = false;
            state.receiver_waker = None;
            (
                std::mem::take(&mut state.queue),
                std::mem::take(&mut state.waiting),
            )
        };
        drop(queued);
        for (_, waker) in waiting {
            waker.wake();
        }
    }
}

#[cfg(test)]
#[cfg(loom)]
mod models {
    use std::task::Poll;

    use loom::thread;

    use super::channel;

    #[test]
    fn two_senders_on_a_full_queue_each_deliver_in_turn() {
        crate::sync::model(|| {
            let (first, mut receiver) = channel::<u32>(1);
            let second = first.clone();
            let sending_one = thread::spawn(move || loom::future::block_on(first.send(1)));
            let sending_two = thread::spawn(move || loom::future::block_on(second.send(2)));
            let mut arrivals = [
                loom::future::block_on(receiver.recv()),
                loom::future::block_on(receiver.recv()),
            ];
            arrivals.sort_unstable();
            assert_eq!(arrivals, [Some(1), Some(2)]);
            assert_eq!(loom::future::block_on(receiver.recv()), None);
            assert_eq!(sending_one.join().ok(), Some(Ok(())));
            assert_eq!(sending_two.join().ok(), Some(Ok(())));
        });
    }

    #[test]
    fn two_clones_waiting_on_a_full_queue_both_deliver() {
        crate::sync::model(|| {
            let (first, mut receiver) = channel::<u32>(1);
            assert!(loom::future::block_on(first.send(0)).is_ok());
            let second = first.clone();
            let third = first.clone();
            drop(first);
            let sending_two = thread::spawn(move || loom::future::block_on(second.send(2)));
            let sending_three = thread::spawn(move || loom::future::block_on(third.send(3)));
            let mut arrivals = [
                loom::future::block_on(receiver.recv()),
                loom::future::block_on(receiver.recv()),
                loom::future::block_on(receiver.recv()),
            ];
            arrivals.sort_unstable();
            assert_eq!(arrivals, [Some(0), Some(2), Some(3)]);
            assert_eq!(loom::future::block_on(receiver.recv()), None);
            assert_eq!(sending_two.join().ok(), Some(Ok(())));
            assert_eq!(sending_three.join().ok(), Some(Ok(())));
        });
    }

    #[test]
    fn a_clone_dropping_leaves_another_clones_wait_in_place() {
        crate::sync::model(|| {
            let (first, mut receiver) = channel::<u32>(1);
            assert!(loom::future::block_on(first.send(0)).is_ok());
            let second = first.clone();
            let third = first.clone();
            drop(first);
            let sending = thread::spawn(move || loom::future::block_on(second.send(2)));
            let dropping = thread::spawn(move || drop(third));
            assert_eq!(loom::future::block_on(receiver.recv()), Some(0));
            assert_eq!(loom::future::block_on(receiver.recv()), Some(2));
            assert_eq!(loom::future::block_on(receiver.recv()), None);
            assert_eq!(sending.join().ok(), Some(Ok(())));
            assert!(dropping.join().is_ok());
        });
    }

    #[test]
    fn one_senders_values_arrive_in_order_through_a_full_queue() {
        crate::sync::model(|| {
            let (sender, mut receiver) = channel::<u32>(1);
            let sending = thread::spawn(move || {
                loom::future::block_on(async {
                    assert!(sender.send(1).await.is_ok());
                    assert!(sender.send(2).await.is_ok());
                    assert!(sender.send(3).await.is_ok());
                });
            });
            loom::future::block_on(async {
                assert_eq!(receiver.recv().await, Some(1));
                assert_eq!(receiver.recv().await, Some(2));
                assert_eq!(receiver.recv().await, Some(3));
                assert_eq!(receiver.recv().await, None);
            });
            assert!(sending.join().is_ok());
        });
    }

    #[test]
    fn a_sender_waiting_on_a_full_queue_sees_the_receiver_drop() {
        crate::sync::model(|| {
            let (sender, receiver) = channel::<u32>(1);
            let sending = thread::spawn(move || {
                loom::future::block_on(async {
                    let _first = sender.send(1).await;
                    sender.send(2).await
                })
            });
            drop(receiver);
            assert!(sending.join().is_ok_and(|second| second.is_err()));
        });
    }

    #[test]
    fn a_waiting_receiver_sees_the_last_sender_drop() {
        crate::sync::model(|| {
            let (sender, mut receiver) = channel::<u32>(1);
            let second = sender.clone();
            let dropping_one = thread::spawn(move || drop(sender));
            let dropping_two = thread::spawn(move || drop(second));
            assert_eq!(loom::future::block_on(receiver.recv()), None);
            assert!(dropping_one.join().is_ok());
            assert!(dropping_two.join().is_ok());
        });
    }

    #[test]
    fn a_receiver_moved_to_another_task_still_gets_the_value() {
        crate::sync::model(|| {
            let (sender, mut receiver) = channel::<u32>(1);
            let sending = thread::spawn(move || loom::future::block_on(sender.send(4)));
            let first = loom::future::block_on(std::future::poll_fn(|context| {
                Poll::Ready(receiver.poll_recv(context))
            }));
            let arrived = match first {
                Poll::Ready(arrived) => arrived,
                Poll::Pending => loom::future::block_on(receiver.recv()),
            };
            assert_eq!(arrived, Some(4));
            assert_eq!(sending.join().ok(), Some(Ok(())));
        });
    }

    #[test]
    fn a_sender_moved_to_another_task_on_a_full_queue_still_delivers() {
        crate::sync::model(|| {
            let (sender, mut receiver) = channel::<u32>(1);
            assert!(loom::future::block_on(sender.send(0)).is_ok());
            let sending = thread::spawn(move || {
                let mut value = Some(1);
                let first = loom::future::block_on(std::future::poll_fn(|context| {
                    Poll::Ready(sender.poll_send(&mut value, context))
                }));
                match first {
                    Poll::Ready(sent) => sent,
                    Poll::Pending => loom::future::block_on(std::future::poll_fn(|context| {
                        sender.poll_send(&mut value, context)
                    })),
                }
            });
            assert_eq!(loom::future::block_on(receiver.recv()), Some(0));
            assert_eq!(loom::future::block_on(receiver.recv()), Some(1));
            assert_eq!(sending.join().ok(), Some(Ok(())));
        });
    }
}
