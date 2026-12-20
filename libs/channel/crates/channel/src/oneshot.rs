use std::fmt;
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};

use crate::raw::{OneshotRx, OneshotTx, oneshot};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Canceled;

impl fmt::Display for Canceled {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("the oneshot sender dropped without sending")
    }
}

impl std::error::Error for Canceled {}

#[must_use]
pub fn channel<T>() -> (Sender<T>, Receiver<T>) {
    let (tx, rx) = oneshot();
    (Sender { tx }, Receiver { rx })
}

pub struct Sender<T> {
    tx: OneshotTx<T>,
}

impl<T> fmt::Debug for Sender<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("Sender").finish_non_exhaustive()
    }
}

impl<T> Sender<T> {
    pub fn send(self, value: T) -> Result<(), T> {
        self.tx.send(value)
    }

    pub fn poll_canceled(&mut self, context: &mut Context<'_>) -> Poll<()> {
        self.tx.poll_closed(context.waker())
    }
}

pub struct Receiver<T> {
    rx: OneshotRx<T>,
}

impl<T> fmt::Debug for Receiver<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("Receiver").finish_non_exhaustive()
    }
}

impl<T> Future for Receiver<T> {
    type Output = Result<T, Canceled>;

    fn poll(self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<Self::Output> {
        self.get_mut()
            .rx
            .poll(context.waker())
            .map(|value| value.ok_or(Canceled))
    }
}

#[cfg(test)]
#[cfg(loom)]
mod models {
    use std::future::Future;
    use std::pin::Pin;
    use std::task::Poll;

    use loom::thread;

    use super::{Canceled, channel};

    #[test]
    fn a_value_sent_from_another_thread_arrives_once() {
        crate::model(|| {
            let (sender, receiver) = channel::<u32>();
            let sending = thread::spawn(move || sender.send(7));
            assert_eq!(loom::future::block_on(receiver), Ok(7));
            assert_eq!(sending.join().ok(), Some(Ok(())));
        });
    }

    #[test]
    fn a_sender_dropped_on_another_thread_cancels_the_receiver() {
        crate::model(|| {
            let (sender, receiver) = channel::<u32>();
            let dropping = thread::spawn(move || drop(sender));
            assert_eq!(loom::future::block_on(receiver), Err(Canceled));
            assert!(dropping.join().is_ok());
        });
    }

    #[test]
    fn a_send_racing_the_receivers_drop_gives_the_value_back_or_delivers_it() {
        crate::model(|| {
            let (sender, receiver) = channel::<u32>();
            let sending = thread::spawn(move || sender.send(9));
            drop(receiver);
            let sent = sending.join().ok();
            assert!(matches!(sent, Some(Ok(()) | Err(9))));
        });
    }

    #[test]
    fn a_sender_waiting_for_the_cancel_sees_the_receiver_drop() {
        crate::model(|| {
            let (mut sender, receiver) = channel::<u32>();
            let dropping = thread::spawn(move || drop(receiver));
            loom::future::block_on(std::future::poll_fn(|context| {
                sender.poll_canceled(context)
            }));
            assert!(dropping.join().is_ok());
            assert_eq!(sender.send(1), Err(1));
        });
    }

    #[test]
    fn a_receiver_moved_to_another_task_still_gets_the_value() {
        crate::model(|| {
            let (sender, mut receiver) = channel::<u32>();
            let sending = thread::spawn(move || sender.send(5));
            let first = loom::future::block_on(std::future::poll_fn(|context| {
                Poll::Ready(Pin::new(&mut receiver).poll(context))
            }));
            let arrived = match first {
                Poll::Ready(arrived) => arrived,
                Poll::Pending => loom::future::block_on(receiver),
            };
            assert_eq!(arrived, Ok(5));
            assert_eq!(sending.join().ok(), Some(Ok(())));
        });
    }

    #[test]
    fn a_sender_moved_to_another_task_still_sees_the_cancel() {
        crate::model(|| {
            let (mut sender, receiver) = channel::<u32>();
            let dropping = thread::spawn(move || drop(receiver));
            let first = loom::future::block_on(std::future::poll_fn(|context| {
                Poll::Ready(sender.poll_canceled(context))
            }));
            if first.is_pending() {
                loom::future::block_on(std::future::poll_fn(|context| {
                    sender.poll_canceled(context)
                }));
            }
            assert!(dropping.join().is_ok());
            assert_eq!(sender.send(1), Err(1));
        });
    }
}
