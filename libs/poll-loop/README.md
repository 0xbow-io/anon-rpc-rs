# poll-loop

One network thread over `poll()` on Unix and `WSAPoll` on Windows, behind the `Net` seam that the Tor driver runs on. The `sim` feature replaces the thread with a deterministic world for simulation seeds.

```rust
use std::sync::mpsc::channel;

use poll_loop::{Net, Runtime, RuntimeConfig};

let runtime = Runtime::start(RuntimeConfig {
    name: "net".to_owned(),
    storage_dir: None,
})
.expect("the loop starts");
let net = runtime.clone();
let (answer, answered) = channel();
runtime
    .spawn(Box::pin(async move {
        let slept = net.sleep_until_ms(net.now_ms() + 1).await;
        answer.send(slept).ok();
    }))
    .expect("the task is queued");
assert_eq!(answered.recv(), Ok(Ok(())));
runtime.shutdown();
```

## Why a loop of its own

The Tor driver needs sockets, timers, name lookups, storage, a clock and entropy, and nothing else. An async runtime brings a scheduler, a timer wheel and a reactor for each platform, and on Windows a reactor over I/O completion ports. The driver holds a few hundred sockets at most, and the same level-triggered `poll()` runs on Windows through `WSAPoll`. The cost is a scan of every watched socket at each wait, in the kernel, where `epoll` and `kqueue` report only the ready ones. With many busy sockets that scan shows in the kernel's share of the work. The crate depends on two libraries in this repository: `channel`, for the one-shot answers of helper threads, and `os-entropy`.

## The seam

`Net` is the whole interface between the driver and the operating system. `Runtime` implements it over the real system, and `sim::World::net` implements it over a simulated one. Every method returns at once or returns a boxed future. Every future and stream works from any executor, a task spawned on the loop or a caller's thread that blocks on it.

- `now_ms` counts milliseconds since the runtime started. It never goes back.
- `unix_time_s` reads the system's wall clock in seconds since the Unix epoch. Nothing orders it against `now_ms`.
- `fill_entropy` fills a buffer from `os-entropy`.
- `sleep_until_ms(deadline_ms)` resolves once `now_ms` has reached the deadline, never earlier. A deadline the loop has already seen pass resolves at the first poll.
- `spawn` queues a task to run on the loop thread. A task that panics is dropped, and the loop goes on.
- `resolve(host, port)` looks a name up on a helper thread and returns at most `ADDRESSES_MAX` addresses, or `NetError::Resolve` when there are none.
- `connect(address)` opens a TCP stream on a helper thread with `CONNECT_TIMEOUT_MS`, turns off Nagle's algorithm and makes the socket non-blocking. A refused connection is `NetError::Refused`, and one that times out is `NetError::Timeout`.
- `ByteStream::poll_read` returns `Ok(0)` at the end of the stream. `poll_write` returns the count of bytes it wrote. `poll_close` shuts the write half, and dropping the stream shuts both halves. A reset is `NetError::Reset`.
- `load(key)` returns the bytes last stored under `key`, or `None` when nothing was stored. `store(key, bytes)` writes the bytes to a staging file, syncs it and renames it over the key's file, then syncs the directory on Unix. A reader sees the old bytes or the new ones. Without a `storage_dir`, `load` returns `None` and `store` succeeds without writing.

A key is 1 to `KEY_BYTES_MAX` bytes of ASCII letters, digits, `-`, `_` and `.`. It doesn't start with `.` and holds no `..`, so a key never names a path outside the directory or a staging file. Any other key is `NetError::Storage(ErrorKind::InvalidInput)`.

`Runtime::shutdown` stops the loop. Every pending read, write, sleep and helper answer then returns `NetError::Shutdown`, and so does every later call. Clones of a `Runtime` share one loop. The loop thread also ends when the last handle, stream, sleep and task are gone.

## Bounds

Every queue and table has a named bound, and a call past it returns a typed error, not a panic.

| Bound | Constant | At the bound |
| --- | --- | --- |
| Tasks queued or running | `TASKS_MAX` | `spawn` returns `Full(Bound::Tasks)` |
| Sleeps waiting | `TIMERS_MAX` | the sleep returns `Full(Bound::Timers)` |
| Open streams | `SOCKETS_MAX` | `connect` returns `Full(Bound::Sockets)` |
| Helper threads | `HELPERS_MAX` | `resolve`, `connect`, `load` and `store` return `Full(Bound::Helpers)` |
| Addresses per lookup | `ADDRESSES_MAX` | the rest are dropped |
| Bytes per stored value | `STORED_BYTES_MAX` | `store` and `load` return `Full(Bound::StoredBytes)` |
| Bytes per key | `KEY_BYTES_MAX` | `Storage(InvalidInput)` |

A slot comes back when its owner is dropped: a stream, a sleep, a finished task or a helper's answer.

## How the loop works

One thread owns the loop. A turn takes the tasks queued by `spawn`, the sleeps armed since the last turn and the streams that asked to be watched. It polls the wake socket and every watched stream, fires the sleeps that are due and polls each ready task. A task that another task wakes during the turn runs in the same turn, for up to `ROUNDS_PER_TURN_MAX` rounds, so a hand-off between two tasks on the loop costs no extra `poll`. Then the next turn starts.

- **Waking the loop.** The loop owns one end of a socket pair: a Unix socket pair, or a loopback TCP pair on Windows. Before it blocks in `poll`, the loop sets an armed flag and checks its queues once more. A handle that queues work takes the flag and writes one byte, so the loop gets at most one byte each time it blocks, and none while it runs. A sequentially consistent fence on both sides keeps the check and the write from passing each other.
- **Tasks.** Each task has a slot and one waker for the slot's lifetime. A wake sets the slot's bit in a ready set of `TASKS_MAX` bits and wakes the loop when the bit was clear. The loop takes the whole set in one swap a word. A stale waker of a finished task can poll the slot's next task once more than needed, which a future allows.
- **Sleeps.** A sleep claims a slot in the timer table at its first poll, with the deadline and the waker, and later polls only swap the waker. The loop moves new deadlines into a binary heap and fires every slot whose deadline has passed. A slot carries a generation, so a heap entry of a sleep that was dropped fires nothing. A sleep that is ready at its first poll never claims a slot.
- **Streams.** A read or write that would block stores the task's waker in the stream's watch. It asks the loop to watch the stream unless an earlier request is still waiting. The loop keeps the directions it watches, polls them and wakes the stored wakers when the socket is ready. A read or write that moves fewer bytes than asked has drained the socket or filled it, so it stores the waker the same way and returns its count. Until the loop reports the socket ready, a read or write in a direction with a stored waker swaps the waker and returns `Pending` without a system call. A caller that polls many streams each turn, as the Tor driver does, then pays a system call only for the streams the loop reported ready. A stream that was dropped leaves the table the next time the loop prunes it.
- **Helpers.** Name lookups, connects and storage run on helper threads, at most `HELPERS_MAX` at once, because the standard library has no non-blocking form of them. A helper answers through a one-shot channel.

### Locks and atomics

The loop owns its tables, the sockets it polls and the heap of deadlines. A few pieces are shared with handles on other threads, and each is the smallest piece that has to be:

- A flag for shutdown, the armed flag, the ready set, one counter for each bound and the newest time the loop has seen are atomics, each one word.
- Each stream's watch is behind its own lock, which a poll takes to store a waker and the loop takes to read the directions and take the wakers.
- The timer table and the spawn queue are each behind one lock. A sleep takes it to claim a slot or swap a waker, `spawn` takes it to queue a task, and the loop takes it once a turn.

A waker can change at every poll, and a future can move to another executor between polls. A message for each change has no bound, and a bounded mailbox makes every poll wait for room when the loop is behind. In the `timers` benchmark, a bounded mailbox with a cloned sender for each sleep and stream retired more than twice the instructions of `tokio`. The locks are held only to swap a waker or move a queue.

The simulated world holds its state behind one lock, because `Net` is `Send` and `Sync`. Only the thread that calls `World::block_on` takes it.

### Unsafe code

The only `unsafe` code is the call to `poll` or `WSAPoll` in the `sys` module, one call each, with a `SAFETY` note. The function takes a mutable slice of entries, and the count it passes is the slice's length. A result larger than the count is an error. The Kani proofs model each system call as a function that writes the `revents` of any entry under the count. They prove that each call stays inside the slice, that every error bit counts as readable and writable, and that each entry asks for the directions it was given. A planted off-by-one, a count one larger than the slice, fails the first proof. Miri can't run either system call, so the integration tests cover the calls on the real system.

## Hosting the driver

The Tor driver is a state machine without I/O. It takes inputs and returns outputs, and a host on top of `Net` carries each output to the seam:

| Driver output | Host call | Input that answers it |
| --- | --- | --- |
| `Connect` | `net.connect(address)` | `Connected`, or `ConnectFailed` with the error |
| `Send` | `poll_write` until every byte is written | none |
| `Close` | `poll_close`, then drop the stream | `Closed` |
| `WakeAt { now_ms }` | `net.sleep_until_ms(now_ms)` | the wake, with `net.now_ms()` |
| `Load` | `net.load(key)` | the bytes, or none |
| `Store` | `net.store(key, bytes)` | none |

A task for each stream reads with `poll_read` and feeds `Received` with the bytes, or `Closed` at the end of the stream or on an error. The host runs as one task on the loop or on its own thread. Under simulation the host runs unchanged on `sim::World::net`.

## Simulation

With the `sim` feature, `sim::World::new(seed)` builds a world whose clock, entropy, names, listeners and connections all come from the seed. `World::block_on` runs a future and every spawned task on the calling thread. It picks the next ready task from the seed, and when none is ready it moves the clock to the next timer or delivery. The same seed gives the same run, and `World::digest` hashes every event of the run so two runs can be compared.

- `World::name` adds a host name, and `World::listen` opens a listener whose `accept` returns the server end of each connection.
- `World::set_faults` sets a refusal rate and a reset rate in parts per thousand, and a largest delivery delay. `World::injected` counts the faults that fired.
- `World::black_hole` makes connects to an address hang, as when a host drops the SYN. Each one fails with `NetError::Timeout` after `CONNECT_TIMEOUT_MS`, as the real loop's connect does.
- A run that stops with no task ready, no timer and no delivery returns `SimError::Stalled`. One that runs past `STEPS_MAX` steps returns `SimError::StepsExhausted`.
- `World::arm` turns on one canary, a defect planted on purpose. Each check that the seeds rely on has one: a clock that overshoots a timer, a pipe that drops a byte, a reader's lost wake, and faults that ignore their setting. `CANARIES` lists them.
- `SIM_TRACE=1` prints each event of a run.

The committed seeds run an echo server, six clients, eight timers and storage, under no faults, under refusals and resets, and under delays. A seed fails when an echo differs, a timer wakes off its deadline or out of order, or a task never reports. It also fails when a task fails with an error its faults don't explain, or a fault fires that the seed didn't ask for. A seed whose faults refused or reset every client is inconclusive. The set fails when a seed fails or when a kind of fault the seeds asked for never fired.

## Checks

- `cargo test -p poll-loop --test runtime` runs the real loop. It covers exchanges in both directions from a caller's thread and from loop tasks, a peer that writes first, and the bounds of tasks, sleeps and streams and their return. It also covers timers in deadline order, shutdown of pending reads and sleeps on other threads, storage and its refused keys, and a refused connect. The last two tests move a sleep and a stream to a new owner, and wake an idle loop with every registration from another thread.
- `cargo test -p poll-loop --features sim --test sim` runs the committed seeds twice and compares the digests, checks that each canary makes a seed fail, checks that the comparator sees a changed run, and checks the world's bounds and its stall report.
- `SIM_FROM=<seed> SIM_COUNT=<count> cargo test --release -p poll-loop --features sim --test sim hunt -- --ignored` runs fresh seeds.
- `cargo kani` in `crates/poll-loop` runs the proofs of the `sys` module.
- `cargo clippy -p poll-loop --features sim --all-targets -- -D warnings`, on the host and with `--target x86_64-pc-windows-msvc`.

## Benchmarks

`bench` is a separate workspace that pins `tokio` as the incumbent. `cargo build --release` there, then `./target/release/poll-loop-bench` runs each scenario on `poll-loop` with tasks on the loop, on `poll-loop` driven from the caller's thread, and on a `tokio` current-thread runtime, each in a child process under `/usr/bin/time -l`. Each pair runs five times and reports the median run's CPU time, retired instructions and peak memory footprint.

- `latency-1` and `latency-64` send one message at a time over one and over 64 connections to echo threads.
- `throughput-1` and `throughput-64` stream bytes both ways over one and over 64 connections.
- `timers` runs rounds of a thousand tasks, each sleeping until one of eight deadlines and reporting back.
- `idle` holds a runtime with nothing to do and reports its threads.
