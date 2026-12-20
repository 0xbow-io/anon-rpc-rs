# channel

Bounded `mpsc` and `oneshot` channels whose ends poll from any executor or thread. The code comes from the `privacy-pools-v2-sdk-channel` crate of the Privacy Pools SDK, copied without change. The SDK crate's `workers` and `batches` modules aren't copied, because nothing here uses them.

```rust
use std::future::Future;
use std::task::{Context, Poll, Waker};

let (sender, mut receiver) = channel::mpsc::channel::<u32>(2);
let mut context = Context::from_waker(Waker::noop());
let mut value = Some(7);
assert_eq!(sender.poll_send(&mut value, &mut context), Poll::Ready(Ok(())));
assert_eq!(receiver.poll_recv(&mut context), Poll::Ready(Some(7)));

let (answer, mut answered) = channel::oneshot::channel();
answer.send("done").expect("the receiver is alive");
assert_eq!(
    std::pin::Pin::new(&mut answered).poll(&mut context),
    Poll::Ready(Ok("done"))
);
```

## mpsc

`mpsc::channel(capacity)` returns a `Sender` and a `Receiver` over a queue of at most `capacity` values. `Sender::poll_send` takes the value out of its `Option` when the queue has room. On a full queue it keeps the value, stores the sender's waker and returns `Pending`, and the next receive wakes every waiting sender. Each clone of a sender has its own place among the waiting senders, so two clones that wait on a full queue both get woken. A channel has at most `SENDERS_MAX` senders. `Receiver::poll_recv` returns `None` once the queue is empty and every sender is gone, and a send after the receiver is gone returns `Closed`.

## oneshot

`oneshot::channel()` returns a `Sender` that sends one value and a `Receiver` that is a future of it. The future returns `Canceled` when the sender is dropped without sending. `Sender::send` gives the value back when the receiver is gone, and `Sender::poll_canceled` resolves once the receiver is dropped.

## Shared state

Each channel's state sits behind one lock, because its two sides live on different threads. The lock is held only to move a value or a waker. A poisoned lock is taken over.

## Checks

The loom models explore every interleaving of the two sides. For `mpsc` they cover deliveries in turn from two senders on a full queue, two waiting clones that both deliver, a clone that drops while another waits, order through a full queue, and a waiting sender that sees the receiver drop. For `oneshot` they cover a value sent from another thread, a sender dropped on another thread, a send that races the receiver's drop, and a sender waiting for the cancel. Run them from `loom`:

```sh
RUSTFLAGS="--cfg loom" cargo test --release --lib
```
