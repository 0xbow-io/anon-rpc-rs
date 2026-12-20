use std::fmt;
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

use crate::sync::{Arc, Lock, register};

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
    let shared = Arc::new(Lock::new(State::Open {
        receiver: None,
        sender: None,
    }));
    (
        Sender {
            shared: Arc::clone(&shared),
        },
        Receiver { shared },
    )
}

enum State<T> {
    Open {
        receiver: Option<Waker>,
        sender: Option<Waker>,
    },
    Sent(T),
    Ended,
    ReceiverDropped,
}

pub struct Sender<T> {
    shared: Arc<Lock<State<T>>>,
}

impl<T> fmt::Debug for Sender<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("Sender").finish_non_exhaustive()
    }
}

impl<T> Sender<T> {
    pub fn send(self, value: T) -> Result<(), T> {
        let waker = {
            let mut state = self.shared.hold();
            let State::Open { receiver, .. } = &mut *state else {
                assert!(
                    matches!(*state, State::ReceiverDropped),
                    "a sender sends once"
                );
                return Err(value);
            };
            let waker = receiver.take();
            *state = State::Sent(value);
            waker
        };
        if let Some(waker) = waker {
            waker.wake();
        }
        Ok(())
    }

    pub fn poll_canceled(&mut self, context: &mut Context<'_>) -> Poll<()> {
        let mut state = self.shared.hold();
        let State::Open { sender, .. } = &mut *state else {
            assert!(
                matches!(*state, State::ReceiverDropped),
                "a sender polls before it sends"
            );
            return Poll::Ready(());
        };
        register(sender, context.waker());
        Poll::Pending
    }
}

impl<T> Drop for Sender<T> {
    fn drop(&mut self) {
        let waker = {
            let mut state = self.shared.hold();
            let State::Open { receiver, .. } = &mut *state else {
                return;
            };
            let waker = receiver.take();
            *state = State::Ended;
            waker
        };
        if let Some(waker) = waker {
            waker.wake();
        }
    }
}

pub struct Receiver<T> {
    shared: Arc<Lock<State<T>>>,
}

impl<T> fmt::Debug for Receiver<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("Receiver").finish_non_exhaustive()
    }
}

impl<T> Future for Receiver<T> {
    type Output = Result<T, Canceled>;

    fn poll(self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<Self::Output> {
        let mut state = self.shared.hold();
        if let State::Open { receiver, .. } = &mut *state {
            register(receiver, context.waker());
            return Poll::Pending;
        }
        match std::mem::replace(&mut *state, State::Ended) {
            State::Sent(value) => Poll::Ready(Ok(value)),
            State::Open { .. } | State::Ended | State::ReceiverDropped => {
                Poll::Ready(Err(Canceled))
            }
        }
    }
}

impl<T> Drop for Receiver<T> {
    fn drop(&mut self) {
        let state = std::mem::replace(&mut *self.shared.hold(), State::ReceiverDropped);
        if let State::Open {
            sender: Some(waker),
            ..
        } = state
        {
            waker.wake();
        }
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
        crate::sync::model(|| {
            let (sender, receiver) = channel::<u32>();
            let sending = thread::spawn(move || sender.send(7));
            assert_eq!(loom::future::block_on(receiver), Ok(7));
            assert_eq!(sending.join().ok(), Some(Ok(())));
        });
    }

    #[test]
    fn a_sender_dropped_on_another_thread_cancels_the_receiver() {
        crate::sync::model(|| {
            let (sender, receiver) = channel::<u32>();
            let dropping = thread::spawn(move || drop(sender));
            assert_eq!(loom::future::block_on(receiver), Err(Canceled));
            assert!(dropping.join().is_ok());
        });
    }

    #[test]
    fn a_send_racing_the_receivers_drop_gives_the_value_back_or_delivers_it() {
        crate::sync::model(|| {
            let (sender, receiver) = channel::<u32>();
            let sending = thread::spawn(move || sender.send(9));
            drop(receiver);
            let sent = sending.join().ok();
            assert!(matches!(sent, Some(Ok(()) | Err(9))));
        });
    }

    #[test]
    fn a_sender_waiting_for_the_cancel_sees_the_receiver_drop() {
        crate::sync::model(|| {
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
        crate::sync::model(|| {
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
        crate::sync::model(|| {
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
