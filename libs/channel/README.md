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

### Simulation

`tests/sim.rs` drives both channels on `poll_loop::sim::World`, whose seed picks every task order and every sleep. `poll-loop` is a dev-dependency with its `sim` feature, so the library itself still depends on nothing.

Each seed runs two `mpsc` lanes with two to four producers each and seeded sleeps before each send. One lane runs at capacity 1 and the other at 2 to 4, and the seed's parity picks which. The draining consumer reads until `poll_recv` returns `None`. The closing consumer reads a seeded number of values and then drops the receiver, early enough that at least one send comes after the drop. Each seed also runs eight `oneshot` pairs, two of each kind:

- a value sent to a waiting receiver
- a sender dropped before it sends
- a receiver dropped while the sender waits in `poll_canceled`
- a receiver's drop racing a sender that waits for the cancel until a seeded deadline

Every task records what it saw in one log, in the order the world ran it. A seed fails when the log shows any of these:

- a producer's values arriving out of order, twice or not at all, or arriving before their send returned
- a queue holding more values than its capacity
- a send returning `Closed` while the receiver lived, or succeeding after it dropped, or a `Closed` send that didn't give its value back
- `poll_recv` returning `None` while a sender lived or a value waited
- a `oneshot` pair taking any order of events other than the ones its kind allows
- the world stalling, every task waiting with no timer due, which is how a lost wake shows

A seed in which no sender ever waited on a full queue is inconclusive. The set passes only when every seed passes or is inconclusive, at least one seed passes, a sender of each lane waited at least once, and the races went both ways.

The canaries are defects planted in the test's tasks, because the library has no simulation feature to plant them in. Each one makes every committed seed fail:

- a consumer that loses its last value
- a consumer that records a value twice
- a consumer that polls with a waker that does nothing
- a producer that records a `Closed` send as delivered
- a `oneshot` sender that waits for the cancel with a waker that does nothing
- lanes built one value larger than their plan
- a sender's drop recorded late
- a `oneshot` value altered on receipt

Two commands run the seeds:

- `cargo test -p channel` runs the 16 committed seeds twice and compares their outcomes, digests included. It also checks that every canary fails every seed and that the comparator sees a changed digest or a reordered log.
- `SIM_FROM=<seed> SIM_COUNT=<count> cargo test --release -p channel --test sim hunt -- --ignored` runs fresh seeds, from seed 1000 by default. `SIM_TRACE=1` prints each event of the world and of the log.

### Loom

The loom models explore every interleaving of the two sides. For `mpsc` they cover deliveries in turn from two senders on a full queue, two waiting clones that both deliver, a clone that drops while another waits, and order through a full queue across three sends. They also cover a waiting sender that sees the receiver drop, a waiting receiver that sees the last sender drop, a receiver that moves to another task while a value arrives, and a waiting sender that moves to another task. For `oneshot` they cover a value sent from another thread, a sender dropped on another thread, a send that races the receiver's drop, and a sender waiting for the cancel. They also cover a receiver that moves to another task and a sender that moves to another task while it waits for the cancel. Run them from `loom`:

```sh
RUSTFLAGS="--cfg loom" cargo test --release --lib
```
