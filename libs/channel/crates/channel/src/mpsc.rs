use std::fmt;
use std::future::poll_fn;
use std::task::{Context, Poll, Waker};

use crate::raw::{Arc, AtomicWaker, Flags, LazyNode, Queue, Taker, Tally, WaitStack};

pub const SENDERS_MAX: u32 = 1 << 16;
const _: () = assert!(SENDERS_MAX > 1);

const RECEIVER_WAITS: u8 = 1;
const SENDERS_WAIT: u8 = 1 << 1;
const RECEIVER_GONE: u8 = 1 << 2;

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
    let (queue, taker) = Queue::new(capacity);
    let shared = Arc::new(Shared {
        queue,
        flags: Flags::new(),
        senders: Tally::new(1),
        receiver: AtomicWaker::new(),
        waits: WaitStack::new(),
    });
    (
        Sender {
            shared: Arc::clone(&shared),
            node: LazyNode::new(),
        },
        Receiver { shared, taker },
    )
}

struct Shared<T> {
    queue: Queue<T>,
    flags: Flags,
    senders: Tally,
    receiver: AtomicWaker,
    waits: WaitStack,
}

pub struct Sender<T> {
    shared: Arc<Shared<T>>,
    node: LazyNode,
}

impl<T> fmt::Debug for Sender<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("Sender").finish_non_exhaustive()
    }
}

impl<T> Clone for Sender<T> {
    fn clone(&self) -> Self {
        let prior = self.shared.senders.add(1);
        assert!(prior > 0, "a cloned sender is alive");
        assert!(
            prior < SENDERS_MAX,
            "a queue has at most SENDERS_MAX senders"
        );
        Self {
            shared: Arc::clone(&self.shared),
            node: LazyNode::new(),
        }
    }
}

impl<T> Sender<T> {
    pub async fn send(&mut self, value: T) -> Result<(), Closed> {
        let mut value = Some(value);
        poll_fn(|context| self.poll_send(&mut value, context)).await
    }

    pub fn poll_send(
        &mut self,
        value: &mut Option<T>,
        context: &mut Context<'_>,
    ) -> Poll<Result<(), Closed>> {
        if let Some(sent) = self.offer(value) {
            return Poll::Ready(sent);
        }
        self.wait(context.waker());
        self.shared.flags.raise(SENDERS_WAIT);
        match self.offer(value) {
            Some(sent) => Poll::Ready(sent),
            None => Poll::Pending,
        }
    }

    pub fn try_send(&self, value: &mut Option<T>) -> Poll<Result<(), Closed>> {
        self.offer(value).map_or(Poll::Pending, Poll::Ready)
    }

    fn offer(&self, value: &mut Option<T>) -> Option<Result<(), Closed>> {
        if self.shared.flags.read() & RECEIVER_GONE != 0 {
            return Some(Err(Closed));
        }
        let Some(taken) = value.take() else {
            return self.shared.queue.has_room().then_some(Ok(()));
        };
        if let Err(back) = self.shared.queue.push(taken) {
            *value = Some(back);
            return None;
        }
        let prior = self.shared.flags.lower(RECEIVER_WAITS);
        if prior & RECEIVER_GONE != 0 {
            self.shared.queue.drain_closed();
            return Some(Err(Closed));
        }
        if prior & RECEIVER_WAITS != 0 {
            self.shared.receiver.wake();
        }
        Some(Ok(()))
    }

    fn wait(&self, waker: &Waker) {
        let node = self.node.get();
        node.waker.register(waker);
        self.shared.waits.push(node);
    }
}

impl<T> Drop for Sender<T> {
    fn drop(&mut self) {
        let prior = self.shared.senders.take(1);
        assert!(prior > 0, "a dropping sender is alive");
        if prior == 1 && self.shared.flags.lower(RECEIVER_WAITS) & RECEIVER_WAITS != 0 {
            self.shared.receiver.wake();
        }
    }
}

pub struct Receiver<T> {
    shared: Arc<Shared<T>>,
    taker: Taker,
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
        if let Some(value) = self.arrive() {
            return Poll::Ready(Some(value));
        }
        if self.shared.senders.read() == 0 {
            return Poll::Ready(self.arrive());
        }
        self.shared.receiver.register(context.waker());
        self.shared.flags.raise(RECEIVER_WAITS);
        if let Some(value) = self.arrive() {
            return Poll::Ready(Some(value));
        }
        if self.shared.senders.read() == 0 {
            return Poll::Ready(self.arrive());
        }
        Poll::Pending
    }

    fn arrive(&mut self) -> Option<T> {
        let value = self.shared.queue.pop(&mut self.taker)?;
        if self.shared.flags.lower(SENDERS_WAIT) & SENDERS_WAIT != 0 {
            self.shared.waits.wake_all();
        }
        Some(value)
    }
}

impl<T> Drop for Receiver<T> {
    fn drop(&mut self) {
        self.shared.flags.lower(RECEIVER_WAITS);
        self.shared.flags.raise(RECEIVER_GONE);
        self.shared.queue.close(&mut self.taker);
        self.shared.waits.wake_all();
    }
}

#[cfg(test)]
#[cfg(loom)]
mod models {
    use std::task::{Context, Poll, Waker};

    use loom::sync::Arc;
    use loom::sync::atomic::{AtomicBool, Ordering};
    use loom::thread;

    use super::channel;

    #[test]
    fn two_senders_on_a_full_queue_each_deliver_in_turn() {
        crate::model_two_senders(|| {
            let (mut first, mut receiver) = channel::<u32>(1);
            let mut second = first.clone();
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
    fn two_senders_racing_into_a_fresh_block_both_deliver() {
        crate::model_two_senders(|| {
            let (mut first, mut receiver) = channel::<u32>(2);
            let mut second = first.clone();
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
    fn a_send_racing_the_receivers_drop_lets_go_of_its_value() {
        crate::model(|| {
            let value = Arc::new(());
            let (mut sender, receiver) = channel::<Arc<()>>(1);
            let sent = Arc::clone(&value);
            let sending = thread::spawn(move || {
                let _outcome = loom::future::block_on(sender.send(sent));
                sender
            });
            drop(receiver);
            let sender = sending.join();
            assert!(sender.is_ok());
            assert_eq!(Arc::strong_count(&value), 1);
        });
    }

    #[test]
    fn two_clones_waiting_on_a_full_queue_both_deliver() {
        crate::model_three_senders(|| {
            let (mut first, mut receiver) = channel::<u32>(1);
            assert!(loom::future::block_on(first.send(0)).is_ok());
            let mut second = first.clone();
            let mut third = first.clone();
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
        crate::model(|| {
            let (mut first, mut receiver) = channel::<u32>(1);
            assert!(loom::future::block_on(first.send(0)).is_ok());
            let mut second = first.clone();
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
        crate::model(|| {
            let (mut sender, mut receiver) = channel::<u32>(1);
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
        crate::model(|| {
            let (mut sender, receiver) = channel::<u32>(1);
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
        crate::model(|| {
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
        crate::model(|| {
            let (mut sender, mut receiver) = channel::<u32>(1);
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
    fn a_send_and_a_poll_after_a_flag_never_both_miss_each_other() {
        crate::model(|| {
            let (sender, mut receiver) = channel::<u32>(1);
            let flag = Arc::new(AtomicBool::new(false));
            let raised = Arc::clone(&flag);
            let sending = thread::spawn(move || {
                let sent = sender.try_send(&mut Some(1)).is_ready();
                (sent, raised.load(Ordering::Acquire), sender)
            });
            let was_raised = flag.swap(true, Ordering::AcqRel);
            let mut quiet = Context::from_waker(Waker::noop());
            let arrived = receiver.poll_recv(&mut quiet);
            let (sent, saw_flag, sender) = sending.join().expect("the sender returns");
            assert!(!was_raised);
            assert!(sent, "an empty queue takes a value");
            assert!(
                saw_flag || arrived == Poll::Ready(Some(1)),
                "the sender missed the flag and the receiver missed the value"
            );
            drop(sender);
        });
    }

    #[test]
    fn a_sender_moved_to_another_task_on_a_full_queue_still_delivers() {
        crate::model(|| {
            let (mut sender, mut receiver) = channel::<u32>(1);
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
