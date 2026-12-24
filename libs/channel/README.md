# channel

Bounded `mpsc` and `oneshot` channels whose ends poll from any executor or thread. The public API comes from the `privacy-pools-v2-sdk-channel` crate of the Privacy Pools SDK. The shared state under it is rewritten here without a lock. The SDK crate's `workers` and `batches` modules aren't copied, because nothing here uses them.

```rust
use std::future::Future;
use std::task::{Context, Poll, Waker};

let (mut sender, mut receiver) = channel::mpsc::channel::<u32>(2);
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

`mpsc::channel(capacity)` returns a `Sender` and a `Receiver` over a queue of at most `capacity` values. `Sender::poll_send` takes the value out of its `Option` when the queue has room. On a full queue it keeps the value, stores the sender's waker and returns `Pending`, and the next receive wakes every waiting sender. Each clone of a sender has its own place among the waiting senders, so two clones that wait on a full queue both get woken. A sender keeps one waker, so `send` and `poll_send` take it as `&mut`: two tasks can't wait through one sender, and a sender that several tasks share is cloned for each send that may wait. `Sender::try_send` takes `&self` and never waits: on a full queue it keeps the value and returns `Pending` without storing a waker. A channel has at most `SENDERS_MAX` senders. `Receiver::poll_recv` returns `None` once the queue is empty and every sender is gone, and a send after the receiver is gone returns `Closed`. A send through a shared sender doesn't compile:

```rust,compile_fail,E0596
let (sender, _receiver) = channel::mpsc::channel::<u32>(1);
let shared = std::sync::Arc::new(sender);
let _waits = shared.send(1);
```

## oneshot

`oneshot::channel()` returns a `Sender` that sends one value and a `Receiver` that is a future of it. The future returns `Canceled` when the sender is dropped without sending. `Sender::send` gives the value back when the receiver is gone, and `Sender::poll_canceled` resolves once the receiver is dropped.

## Shared state

The crate shares state through atomics instead of a lock. Its one module with `unsafe` code, `raw`, holds the state the two sides share behind a safe API, and the `mpsc` and `oneshot` modules are safe code over it.

- A `oneshot` channel is one allocation: a state byte, a slot for the value and a slot for each side's waker. Each side changes the state byte with one atomic read-modify-write, so whichever side acts second sees the first. The sender writes the value before it marks the channel sent, and the receiver reads the value only after it sees that mark. A side changes its waker only while its waker's flag is down, and the other side reads that waker only after it saw the flag up.
- An `mpsc` channel allocates its shared state and a table of entries when it's made, and no value cells. Each entry stands for one block of cells. A block holds 32 cells, or the capacity rounded up to a power of two when that's fewer. The table has an entry for each block the capacity fills, plus one more. The first send into an entry's block allocates the block, or takes a spare one.
- A send claims the next position by moving `tail` forward while `tail - head` is below the capacity, so the capacity bounds the queued values exactly. It writes its value into the position's cell, then raises the cell's bit in the entry's ready word. The receiver reads the cell at `head` once that bit is up, and after it reads a block's last cell it clears the entry. It keeps the block as one of `SPARES_MAX` spares, or frees it when every spare slot is taken.
- A claim stays less than the capacity ahead of `head`, so a send reaches an entry only after the receiver cleared that entry's last block. Memory follows the queued values: a channel holds the blocks its queued values sit in and at most `SPARES_MAX` spares. A send allocates only when its entry has no block and every spare slot is empty, and a receive allocates nothing.
- One flag byte records a waiting receiver, waiting senders and a dropped receiver. The receiver keeps one waker. A dropping receiver lowers its waiting flag before it raises the dropped one, so the last sender's drop never wakes the task that held a receiver already gone. Such a stale wake cost a C ABI call a wake of the network loop when it freed its operation. On its first wait, each sender clone allocates a node that it pushes on a lock-free stack of waiting senders. A receive that frees a cell while senders wait takes the whole stack and wakes each node once.
- When the receiver drops, it drops the values left in the queue. A send that finds the receiver gone after it wrote its value asks for a drain. A count of drain requests lets one thread drain at a time, and the draining thread drains again for each request that arrived while it drained.
- A claim that keeps losing its race gives up after `TRIES_MAX` tries and takes the waiting path, which tries again after it raises its flag.

The crate denies `unsafe_code` and allows it on `raw` alone. Each `unsafe` block holds one operation, with a `// SAFETY:` comment that says why it's sound, and Clippy's `undocumented_unsafe_blocks` and `multiple_unsafe_ops_per_block` lints deny any other block.

## Checks

### Simulation

`tests/sim.rs` drives both channels on `poll_loop::sim::World`, whose seed picks every task order and every sleep. `poll-loop` is a dev-dependency with its `sim` feature, so the library itself still depends on nothing.

Each seed runs two `mpsc` lanes with two to four producers each and seeded sleeps before each send. One lane runs at capacity 1 and the other at 2 to 4, and the seed's parity picks which. The seed also picks whether a lane's producers each own a clone or share one sender and clone it for each send. The draining consumer reads until `poll_recv` returns `None`. The closing consumer reads a seeded number of values and then drops the receiver, early enough that at least one send comes after the drop. Each seed also runs eight `oneshot` pairs, two of each kind:

- a value sent to a waiting receiver
- a sender dropped before it sends
- a receiver dropped while the sender waits in `poll_canceled`
- a receiver's drop racing a sender that waits for the cancel until a seeded deadline

Each seed also parks a receiver on an empty `mpsc` queue with a waker it watches, drops it at a seeded time, and drops two senders at seeded times.

Every task records what it saw in one log, in the order the world ran it. A seed fails when the log shows any of these:

- a producer's values arriving out of order, twice or not at all, or arriving before their send returned
- a queue holding more values than its capacity
- a send returning `Closed` while the receiver lived, or succeeding after it dropped, or a `Closed` send that didn't give its value back
- `poll_recv` returning `None` while a sender lived or a value waited
- a `oneshot` pair taking any order of events other than the ones its kind allows
- the world stalling, every task waiting with no timer due, which is how a lost wake shows
- the parked receiver's waker woken after the receiver dropped

A seed in which no sender ever waited on a full queue is inconclusive. The set passes only when every seed passes or is inconclusive, at least one seed passes, a sender of each lane waited at least once, two sends of one shared lane waited, and the races went both ways, and the parked receiver dropped before its last sender in some seeds and after it in others.

The canaries are defects planted in the test's tasks, because the library has no simulation feature to plant them in. Each one makes every committed seed fail:

- a consumer that loses its last value
- a consumer that records a value twice
- a consumer that polls with a waker that does nothing
- a producer that records a `Closed` send as delivered
- a `oneshot` sender that waits for the cancel with a waker that does nothing
- lanes built one value larger than their plan
- a sender's drop recorded late
- a `oneshot` value altered on receipt
- the parked receiver's task waking its own waker after the drop

Two commands run the seeds:

- `cargo test -p channel` runs the 16 committed seeds twice and compares their outcomes, digests included. It also checks that every canary fails every seed and that the comparator sees a changed digest or a reordered log.
- `SIM_FROM=<seed> SIM_COUNT=<count> cargo test --release -p channel --test sim hunt -- --ignored` runs fresh seeds, from seed 1000 by default. `SIM_TRACE=1` prints each event of the world and of the log.

### Loom

The loom models explore every interleaving of the two sides. The models with two senders run with at most two preemptions, the model with three senders with at most one, and the rest with at most three. For `mpsc` they cover deliveries in turn from two senders on a full queue, two senders that race to fill a block no send has used, two waiting clones that both deliver, a clone that drops while another waits, and order through a full queue across three sends. A send that races the receiver's drop has a model, which checks that the value is let go either way. A sender that sends and then reads a flag, against a receiver that raises the flag and then polls, has a model, which checks that one of them sees the other. Each side's step on the queue's flags word orders them. anon-rpc's worker relies on this: a call hands its stop handle and then reads whether the worker closed, and a closing worker marks itself closed and then takes the handles. They also cover a waiting sender that sees the receiver drop, a waiting receiver that sees the last sender drop, a receiver that moves to another task while a value arrives, and a waiting sender that moves to another task. For `oneshot` they cover a value sent from another thread, a sender dropped on another thread, a send that races the receiver's drop, and a sender waiting for the cancel. They also cover a receiver that moves to another task and a sender that moves to another task while it waits for the cancel. Run them from `loom`:

```sh
RUSTFLAGS="--cfg loom" cargo test --release --lib
```

### Kani

`cargo kani` in `crates/channel` runs the proofs in `src/raw/proofs.rs`, which reach every `unsafe` block of `raw`:

- `an_atomic_waker_keeps_the_last_waker_and_wakes_it_once` covers the waker cell of a receiver or a waiting sender, and `a_wake_during_a_register_reaches_the_registered_waker` covers the take that a register makes when a wake arrived during it.
- `a_oneshot_hands_its_value_over_once_in_any_order` covers the value and waker slots of a `oneshot` across every order of polls, waker changes, sends and drops.
- `a_queue_returns_its_values_in_order_and_drops_the_rest` covers the cells and blocks of an `mpsc` queue at a capacity of two across every order of eight pushes and pops. That takes the queue around its table of entries and back, through spare blocks, and drops the values left. It checks that the values come out in order.
- `a_closed_queue_drops_each_value_once` covers the drains of a closed queue: the receiver's drain, a request that arrives before it, and a send after it.
- `a_wait_stack_wakes_each_node_once_and_lets_go_of_it` covers the nodes of the stack of waiting senders.

Kani runs one thread, so the proofs check memory safety and order, and the loom models check the interleavings.

### Miri

`cargo +nightly miri test -p channel` runs the committed seeds and the example at the top of this page under Miri, which checks every access the `unsafe` blocks make for undefined behavior. The loom models don't run under Miri, because loom replaces the atomics and cells that Miri checks.

