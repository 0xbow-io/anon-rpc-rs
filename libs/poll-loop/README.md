# poll-loop

One network thread over `kqueue` on Apple systems, `epoll` on Linux and Android, and `poll()` or `WSAPoll` elsewhere, behind the `Net` seam that the Tor driver runs on. The `sim` feature replaces the thread with a deterministic world for simulation seeds.

```rust
use std::sync::mpsc::channel;

use poll_loop::{Net, Runtime, RuntimeConfig};

let runtime = Runtime::start(RuntimeConfig {
    name: "net".to_owned(),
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

The Tor driver needs sockets, timers, name lookups, storage, a clock and entropy, and nothing else. An async runtime brings a work-stealing scheduler, a timer wheel and a reactor for each platform, and on Windows a reactor over I/O completion ports. The driver holds a few hundred sockets at most. On Apple systems, Linux and Android the loop waits on the kernel's own queue, `kqueue` or `epoll`, which reports only the sockets that became ready. Other systems, Windows among them, keep the level-triggered `poll()` or `WSAPoll`, which scans every watched socket at each wait. The crate depends on two libraries in this repository: `channel`, for the one-shot answers of helper threads and the loop's mailbox, and `os-entropy`.

## The seam

`Net` is the whole interface between the driver and the operating system. `Runtime` implements it over the real system, and `sim::World::net` implements it over a simulated one. Every method returns at once or returns a boxed future. Every future and stream works from any executor, a task spawned on the loop or a caller's thread that blocks on it.

- `now_ms` counts milliseconds since the runtime started. It never goes back.
- `unix_time_s` reads the system's wall clock in seconds since the Unix epoch. Nothing orders it against `now_ms`.
- `fill_entropy` fills a buffer from `os-entropy`.
- `sleep_until_ms(deadline_ms)` resolves once `now_ms` has reached the deadline, never earlier. A deadline the loop has already seen pass resolves at the first poll. `Runtime::unboxed_sleep_until_ms` returns the same future as a `Sleep`, without the box.
- `spawn` queues a task to run on the loop thread. A task that panics is dropped, and the loop goes on.
- `poll_heavy` asks for one of the turn's heavy steps before a poll that runs long on the CPU, such as a TLS handshake step. On the loop thread it is ready for `HEAVY_STEPS_PER_TURN_MAX` polls a turn; a task that asks past that waits, in the order it asked, for a later turn, so one turn runs a bounded amount of heavy work and the sleeps and streams that become ready meanwhile run between heavy steps. On any other thread it is ready at once. An implementation that keeps no turns, the default, is always ready.
- `resolve(host, port)` returns an IP address literal at once. It looks any other name up on a helper thread and returns at most `ADDRESSES_MAX` addresses, or `NetError::Resolve` when there are none.
- `connect(address)` opens a non-blocking TCP stream and turns off Nagle's algorithm. With a kernel queue the connect runs on the loop and a sleep bounds it at `CONNECT_TIMEOUT_MS`; elsewhere it runs on a helper thread with the same timeout. A refused connection is `NetError::Refused`, and one that times out is `NetError::Timeout`.
- `ByteStream::poll_read` returns `Ok(0)` at the end of the stream. `poll_write` returns the count of bytes it wrote. `poll_close` shuts the write half, and dropping the stream shuts both halves. A reset is `NetError::Reset`. `answered` says whether a stream that opens before its far end answers, such as a Tor stream before `CONNECTED`, has had that answer. It's `None` for a stream that is connected once it opens, which is the default. `rest` tells the stream that the caller keeps it for later and has no call on it until the next write, so a network that pays for open streams can end it. It returns `false` when the caller must drop the stream instead. The default does nothing and returns `true`.
- `load(dir, key)` returns the bytes last stored under `key` in `dir`, or `None` when nothing was stored. `store(dir, key, bytes)` creates `dir` if needed, writes the bytes to a staging file, syncs it and renames it over the key's file, then syncs the directory on Unix. A reader sees the old bytes or the new ones.

A key is 1 to `KEY_BYTES_MAX` bytes of ASCII letters, digits, `-`, `_` and `.`. It doesn't start with `.` and holds no `..`, so a key never names a path outside the directory or a staging file. Any other key is `NetError::Storage(ErrorKind::InvalidInput)`.

## Caller-side drivers

On a kernel queue, `Runtime::driver` gives the calling thread a `Driver`: a kernel queue of its own that takes the readiness of every stream the thread polls. A stream polled on that thread moves its registration from the loop's queue, or another driver's, to this one, so a response wakes the caller's thread directly and the loop thread stays asleep. A thread holds one driver at a time, and a driver stays on its thread.

- `Driver::block_on(future)` runs a future on the thread and sleeps in the driver's queue between polls. A waker from another thread, such as a sleep that fires on the loop, wakes the queue through its user event.
- `Driver::turn` takes the edges waiting in the queue without blocking and wakes their callers. A caller on another executor registers the driver's descriptor, `AsRawFd`, with its own reactor and turns the driver whenever the descriptor is readable; the `direct` benchmark of `anon-rpc` does so with a `tokio` `AsyncFd`. Such a reactor is edge-triggered. A queue inside it never reports the edges a turn left behind: `kqueue` reports readable again only when the queue goes from empty to holding an edge, and `epoll` only when a new edge arrives. A turn therefore waits again while a wait fills its 64-edge buffer, up to enough waits for every edge the queue can hold. If edges still remain, it fires the queue's user event so that the reactor hears of them.
- A thread that installs a driver turns it. A stream whose last poll parked on a driver wakes only when that driver turns, or when another thread polls the stream and takes it over. Dropping a driver wakes every caller parked on it, so their next polls move their streams elsewhere.
- A stream polled from a thread without a driver parks on the loop. Without a kernel queue `Runtime::driver` returns `NetError::Io(ErrorKind::Unsupported)`.

`on_loop_thread()` tells whether the calling thread runs a loop, so a host can refuse to block a loop on itself. `Runtime::shutdown` stops the loop. Every pending read, write, sleep and helper answer then returns `NetError::Shutdown`, and so does every later call. Clones of a `Runtime` share one loop. The loop thread starts at the first spawn, sleep, stream or helper wait, not when the runtime is made, so a runtime that is never used starts no thread; a thread that can't start fails that call with its `NetError::Io`, shuts the runtime down and fails every later call with `NetError::Shutdown`. A shutdown before the first use drops the loop's parts and starts nothing. The loop thread also ends when the last handle, stream, sleep and task are gone. On Apple systems, Linux and Android the loop and helper threads start through `pthread_create`, detached, with a 2 MiB stack, the standard library's default, and the runtime's name, cut to 15 bytes on Linux and Android. The standard library's spawn cost about 44,000 more instructions per thread on macOS, for a join handle, a Rust-side name and an alternate signal stack that nobody uses: the loop is never joined. Each thread asks for a 64 KiB guard page below its stack, more than the 16 KiB macOS gives by default and the one page glibc and bionic give, so an overflow faults on the guard; on macOS a thread that overflows it dies with `SIGBUS`. A stack overflow on these threads still kills the process, but it no longer prints Rust's `has overflowed its stack` message, because the standard library installs its alternate signal stack only on threads it starts. A panic outside the loop's tasks ends the thread, as before. A new worker's first call took 438K to 444K instructions this way, 457K to 468K with `std::thread`, and 461K to 466K on beta.3. Other systems, and builds under Miri, which can't call `pthread_create`, keep `std::thread`.

## Bounds

Every queue and table has a named bound, and a call past it returns a typed error, not a panic.

| Bound | Constant | At the bound |
| --- | --- | --- |
| Tasks queued or running | `TASKS_MAX` | `spawn` returns `Full(Bound::Tasks)` |
| Host tasks queued or running, of those | `HOST_TASKS_MAX` | `spawn_host` returns `Full(Bound::HostTasks)` |
| Sleeps waiting | `TIMERS_MAX` | the sleep returns `Full(Bound::Timers)` |
| Open streams | `SOCKETS_MAX` | `connect` returns `Full(Bound::Sockets)` |
| Sleeps waiting, with a kernel queue | `TIMERS_MAX` | a `connect` still in progress returns `Full(Bound::Timers)` |
| Helper threads | `HELPERS_MAX` | `resolve`, `load` and `store`, and `connect` without a kernel queue, wait for a helper to finish |
| Callers waiting for a helper | `HELPER_WAITERS_MAX` | the same calls return `Full(Bound::Helpers)` |
| Addresses per lookup | `ADDRESSES_MAX` | the rest are dropped |
| Bytes per stored value | `STORED_BYTES_MAX` | `store` and `load` return `Full(Bound::StoredBytes)` |
| Bytes per key | `KEY_BYTES_MAX` | `Storage(InvalidInput)` |
| Heavy steps a turn | `HEAVY_STEPS_PER_TURN_MAX` | `poll_heavy` waits for a later turn; past `TASKS_MAX` tasks waiting it is ready at once |

A slot comes back when its owner is dropped: a stream, a sleep, a finished task or a helper's answer.

A loop holds 2,048 tasks. `spawn_host` takes at most 1,024 of them for calls from a host, so a host that starts many calls at once can't take the slots the loop's own work needs.

## How the loop works

One thread owns the loop. A turn sets the armed flag, then takes the tasks queued by `spawn`, the sleeps armed since the last turn and the mailbox, each only when a bit of a shared pending word says it changed. It waits on the kernel, fires the sleeps that are due and polls each ready task. A task that another task wakes during the turn runs in the same turn, for up to `ROUNDS_PER_TURN_MAX` rounds. A task that asks for a heavy step past the turn's share waits in a queue on the loop thread; at the end of each turn the loop wakes as many of them as a turn grants, in the order they asked, and polls the kernel without waiting at the next turn, so ready streams and due sleeps run before the next heavy step. Then the next turn starts. While tasks stay ready, a turn skips the wait, up to `BUSY_TURNS_MAX` turns in a row: a task that wakes another task on the loop then costs no system call, and a ready stream waits at most that many turns. The loop ends on shutdown, or once the last handle is dropped and no task is left; the drop of the last handle wakes it.

- **Waking the loop.** Before it waits, the loop sets an armed flag and checks its queues once more. A handle that queues work marks the pending word, takes the flag and wakes the loop, so the loop gets at most one wake each time it blocks, and none while it runs. A sequentially consistent fence on both sides keeps the check and the wake from passing each other. The wake is a user event on `kqueue` and an `eventfd` on `epoll`. Without a kernel queue it is one byte on a socket pair: a Unix socket pair, or a loopback TCP pair on Windows.
- **Tasks.** Each task has a slot and one waker for the slot's lifetime. A wake sets the slot's bit in a ready set of `TASKS_MAX` bits, sets the word's bit in a summary word, and wakes the loop when the slot's bit was clear. The loop swaps the summary and then only the words it names. A stale waker of a finished task can poll the slot's next task once more than needed, which a future allows.
- **Sleeps.** A sleep claims a slot in the timer table at its first poll, with the deadline and the waker, and later polls only swap the waker. The loop moves new deadlines into a binary heap and fires every slot whose deadline has passed. A slot carries a generation, so a heap entry of a sleep that was dropped fires nothing. Before it waits, the loop pops such entries off the top of the heap, so a dropped sleep's deadline never wakes it. A sleep that is ready at its first poll never claims a slot. Before it claims one, that poll reads the clock, so a sleep first polled past its deadline is ready even while the loop waits and its own view of the time lags.
- **Streams on a kernel queue.** `connect` gives each socket a token and registers it, edge-triggered for reads, with the queue of the thread that polls it: the driver installed on that thread, or the loop's. Writes join the registration when a write first returns `WouldBlock`, so a stream that never fills its send buffer gets no write events. Each queue's owner, the loop or a driver, keeps a table from token to socket and parked wakers on its own thread. On an event it counts the edge in the socket's counter for that direction and wakes the parked waker. A stream remembers which queue holds its registration. A poll on a thread with another driver, or a poll on a thread without one when the registration sits in a driver, moves it: the stream deletes the socket from the old queue and adds it to the new one, which reports at once any data already waiting. A read or write that returns `WouldBlock` on the queue owner's thread stores the waker in that table, which the same thread reads, so it needs no lock and no recheck. From a thread without a driver it sends the loop a park message with the waker and the edge count it read, then checks the count again: when the loop finds the count moved, or the poller does, the caller tries again. A later poll with no new edge since the last `WouldBlock` parks without a system call. Every poll that returns `WouldBlock` parks the waker it was given, `Waker::noop` included, so a caller can free the task whose waker is parked by polling once with a waker that does nothing. Dropping a stream closes its socket, and every queue forgets it.
- **Streams without a kernel queue.** A read or write that returns `WouldBlock` sends the loop a park message with the task's waker, unless the same waker is still parked for that direction. The loop keeps the wakers in its table, polls the directions that have one and wakes them when the socket is ready. A stream that was dropped shuts both halves at once and leaves the table the next time the loop prunes it.
- **Helpers.** Name lookups and storage, and connects without a kernel queue, run on helper threads, at most `HELPERS_MAX` at once, because the standard library has no non-blocking form of them. A helper answers through a one-shot channel. A call that finds every helper busy sends its task's waker to the loop and waits; each helper that finishes asks the loop to wake every waiter, and each waiter tries again. A waiter sends its waker before its second try, so a helper that finishes between the two tries can't leave it asleep. The loop counts each time it empties the queue of waiters. A woken waiter that finds every helper busy again sees the new count and sends its waker again.

### No locks

The loop owns its tables, the sockets it polls, the heap of deadlines and every parked waker. The crate's own code takes one lock, around the start of the loop thread; whatever the `channel` queues do inside is theirs. A few pieces are shared with handles on other threads, and each is the smallest piece that has to be:

- A flag for shutdown, a flag for the last handle's drop, the armed flag, the pending word, the ready set and its summary, one counter for each bound, the newest time the loop has seen, the token sequence, each socket's two edge counters, and without a kernel queue each socket's two parked bits are atomics, each one word.
- The timer claims are `TIMERS_MAX` bits and one generation for each slot, all atomics. A sleep claims a free bit with `fetch_or`, and dropping it bumps the slot's generation before it clears the bit, so the loop skips any deadline whose generation has moved. The generations live in chunks of 64, one for each word of bits, and the first claim in a word installs its chunk with a compare-and-swap; a claim that loses the race frees its own chunk and uses the winner's. A loop that holds a few sleeps keeps 512 bytes of generations instead of 8 KiB.
- The start of the loop thread is one state word and the loop's parts behind a lock. The first use takes the lock, takes the parts and starts the thread, and every later use reads the word. The lock exists because the thread is started from whichever thread uses the runtime first, an OS boundary; no other path takes it.
- Wakers, tasks and deadlines reach the loop through bounded `channel::mpsc` queues, and the loop alone drains them, in the turns that the pending word names. A sleep sends its slot, its deadline and its waker when it first parks and again only when its waker changes; it fires when the loop's newest time reaches its deadline. `spawn` sends the task with the permit that counts it, so the queue of `TASKS_MAX` always has room. A call that finds every helper busy sends its waker, then tries again, and a finishing helper only marks the pending word, so the loop wakes every waiter.
- On a kernel queue, a parked waker lives in the table of the queue that watches its socket, on the thread that owns that queue. A poll from a thread without a driver sends its waker to the loop as a park message. Without a kernel queue, a poll sets the socket's parked bit for its direction and sends a park message unless the bit is still set with the same waker, and the loop clears the bit before it wakes the waker.
- The mailbox is a bounded `channel::mpsc` queue of `SOCKETS_MAX` entries on a kernel queue, carrying a socket's token when its registration moves to the loop and each park message from a thread without a driver, and a standard unbounded channel without one. The loop drains it when the pending word says so. On a kernel queue it also drains it when an event carries a token the table lacks. A token's entry is in the mailbox before its socket is registered, so the drain always finds it.

A waker can change at every poll, and a future can move to another executor between polls, so a sleep or stream sends a message only when its waker changes or after the loop has taken the last one. When a queue is full, the poll wakes the loop and its own task and tries again. At shutdown the loop drains every queue and wakes each waker it finds there, then drops the receivers, so a later send fails with `NetError::Shutdown`.

The simulated world keeps its state in cells of the thread that made it, because `Net` is `Send` and `Sync` while the world runs on one thread. A task's waker sends its key through a standard channel, so a wake from any thread reaches the world, which drains the channel before it picks the next task.

### Unsafe code

Outside the timer chunks, whose three `unsafe` blocks install, read and free a chunk under their `SAFETY` notes, the only `unsafe` code is in the `sys` module. It calls `poll` or `WSAPoll`, or the kernel queue: `kqueue`, `kevent` and `fcntl` on Apple systems, and `epoll_create1`, `epoll_ctl`, `epoll_wait` and `eventfd` on Linux and Android. The non-blocking connect calls `socket` and `connect`, plus `fcntl` and `setsockopt` on Apple systems. Each block makes one call under a `SAFETY` note. Each call takes a slice, a single struct laid out as the system header declares it, or plain integers, and the count it passes is the slice's length. A result larger than the count is an error. Each fresh descriptor goes into an `OwnedFd` at once, so it closes on every path. The Kani proofs model `poll` and `WSAPoll` as functions that write the `revents` of any entry under the count. They prove that each call stays inside the slice, that every error bit counts as readable and writable, and that each entry asks for the directions it was given. A planted off-by-one, a count one larger than the slice, fails the first proof. The kernel-queue and socket proofs model each call as reading or writing any entry under the count it is given, and returning any result. They prove that opening a queue, registering, watching writes, deregistering and waiting pass only the changes and the event list they own, and that the connect passes only its address and the Apple socket options only their one flag. A planted count or length one too large fails each of them, and so does a socket opened without its error check. Miri can't run the system calls, so the integration tests cover them on the real system, on macOS and on Linux.

## Hosting the driver

The Tor driver is a state machine without I/O. It takes inputs and returns outputs, and a host on top of `Net` carries each output to the seam:

| Driver output | Host call | Input that answers it |
| --- | --- | --- |
| `Connect` | `net.connect(address)` | `Connected`, or `ConnectFailed` with the error |
| `Send` | `poll_write` until every byte is written | none |
| `Close` | `poll_close`, then drop the stream | `Closed` |
| `WakeAt { now_ms }` | `net.sleep_until_ms(now_ms)` | the wake, with `net.now_ms()` |
| `Load` | `net.load(dir, key)` | the bytes, or none |
| `Store` | `net.store(dir, key, bytes)` | none |

A task for each stream reads with `poll_read` and feeds `Received` with the bytes, or `Closed` at the end of the stream or on an error. The host runs as one task on the loop or on its own thread. Under simulation the host runs unchanged on `sim::World::net`.

## Simulation

With the `sim` feature, `sim::World::new(seed)` builds a world whose clock, entropy, names, listeners and connections all come from the seed. `World::block_on` runs a future and every spawned task on the calling thread. A task that panics is dropped and the world goes on, as on the loop thread. It picks the next ready task from the seed, and when none is ready it moves the clock to the next timer or delivery. The same seed gives the same run, and `World::digest` hashes every event of the run so two runs can be compared.

- `World::name` adds a host name, and `World::listen` opens a listener whose `accept` returns the server end of each connection.
- `World::set_faults` sets a refusal rate and a reset rate in parts per thousand, and a largest delivery delay. `World::set_connect_timeouts` sets a rate, in parts per thousand, of connects whose handshake never answers; such a connect returns `NetError::Timeout` once `CONNECT_TIMEOUT_MS` has passed, as the real loop's sleep does. `World::injected` counts the faults that fired.
- `World::set_heavy_deferrals` sets a rate, in parts per thousand, of `poll_heavy` calls that the world puts off: the task waits until the world's next step, where it can be put off again. `World::heavy_deferrals` counts them.
- `World::black_hole` makes connects to an address hang, as when a host drops the SYN. Each one fails with `NetError::Timeout` after `CONNECT_TIMEOUT_MS`, as the real loop's connect does.
- A run that stops with no task ready, no timer and no delivery returns `SimError::Stalled`. One that runs past `STEPS_MAX` steps returns `SimError::StepsExhausted`.
- `World::arm` turns on one canary, a defect planted on purpose. Each check that the seeds rely on has one: a clock that overshoots a timer, a pipe that drops a byte, a reader's lost wake, faults that ignore their setting, a connect that times out early, a closed driver that strands the wakes routed to it, a driver turn that drops an edge, a driver turn that leaves edges behind, a panicking task that ends every task on its loop, and a heavy step put off that is never woken again. `CANARIES` lists them.
- `World::driver` opens a `SimDriver`, a caller-side driver of the simulated world. `SimDriver::poll_in` and `SimDriver::enter` poll a future on the driver's thread, so each stream it parks routes its next wake to the driver, and `SimDriver::turned` waits for routed wakes and delivers them. Like a kernel queue inside an edge-triggered reactor, it takes at most `TURN_EDGES_MAX` wakes per wait and hears of new wakes only when the driver held none. `SimDriver::pending_most` is the most wakes the driver held at once. `SimDriver::close` models a caller that stops turning: it hands its waiting wakes back, and later wakes go straight to their tasks. At most `DRIVERS_MAX` drivers open in one world.
- `SIM_TRACE=1` prints each event of a run.

The committed seeds run an echo server, six clients, eight timers and storage, with each client's polls spread by the seed over the loop and two drivers, plus up to 96 clients pinned to one driver that start within 40 ms, one driver closing at a seeded time mid-run, and three heavy steps per client after it connects, of which every even seed puts off three in ten, under no faults, under refusals, resets and unanswered connects, and under delays. A seed fails when an echo differs, a timer wakes off its deadline or out of order, a connect times out before `CONNECT_TIMEOUT_MS`, or a task never reports. It also fails when a task fails with an error its faults don't explain, or a fault fires that the seed didn't ask for. A seed whose faults refused or reset every client is inconclusive. The set fails when a seed fails, when a kind of fault the seeds asked for never fired, when no driver ever held more than `TURN_EDGES_MAX` wakes, or when no seed put off a heavy step.

## Checks

- `cargo test -p poll-loop --test runtime` runs the real loop. It covers exchanges in both directions from a caller's thread and from loop tasks, a peer that writes first, and the bounds of tasks, sleeps and streams and their return. It also covers timers in deadline order, shutdown of pending reads and sleeps on other threads, storage and its refused keys, a refused connect, more lookups at once than there are helpers, and 64 tasks that each take four heavy steps, which all finish, while a caller's thread takes one at once. Two tests move a sleep and a stream to a new owner, and wake an idle loop with every registration from another thread. On a kernel queue, four more run a driver's caller both ways, move a stream between drivers and the loop mid-exchange, hand a stopped driver's caller back, and race two drivers for one stream's edges.
- `cargo test -p poll-loop --test wakes`, on Linux, drops sleeps the loop already holds and counts the loop thread's voluntary context switches past their deadlines.
- `cargo test -p poll-loop --test threads` drops idle runtimes and checks that each loop thread ends. It runs on macOS and Linux, in a process of its own so other tests' threads don't count.
- `cargo test -p poll-loop --features sim --test sim` runs the committed seeds twice and compares the digests, checks that each canary makes a seed fail, checks that the comparator sees a changed run, and checks the world's bounds and its stall report.
- `SIM_FROM=<seed> SIM_COUNT=<count> cargo test --release -p poll-loop --features sim --test sim hunt -- --ignored` runs fresh seeds.
- `cargo kani` in `crates/poll-loop` runs the proofs of the `sys` module.
- `RUSTFLAGS="--cfg loom" cargo test --release` in `loom` runs the loom models over every interleaving, with at most three preemptions. They build the crate's `start` and `claims` modules on loom's atomics and lock. Two first uses start one thread and both see it running; a use that races a shutdown either starts the thread or finds the parts dropped, never both; a shutdown before any use starts nothing; a thread that can't start fails both racing uses and every later one; and two claims that race to install one chunk each keep their slot's generation. A planted canary fails each model: a start that reports the thread running before it started, a failed start marked as started, a shutdown that leaves the parts behind, and a chunk installed with a plain store.
- `cargo clippy -p poll-loop --features sim --all-targets -- -D warnings`, on the host and with `--target x86_64-pc-windows-msvc` and `--target x86_64-unknown-linux-gnu`.

## Benchmarks

`bench` is a separate workspace that pins `tokio` as the incumbent. `cargo build --release` there, then `./target/release/poll-loop-bench [scenario...]` runs each scenario on `poll-loop` with tasks on the loop, on `poll-loop` driven from the caller's thread, and on a `tokio` current-thread runtime, each in a child process. The echo peers run in the parent process, so a child counts only its runtime's work. The runtimes take turns, `BENCH_REPEATS` runs each (five by default), and `BENCH_RUNTIMES` picks a comma-separated subset. Each line reports the minimum, median and maximum of CPU time, peak memory, resident set, voluntary and involuntary context switches and wall time. On macOS each child runs under `/usr/bin/time -l`, which adds retired instructions, elapsed cycles and the peak memory footprint. On Linux the child reads its own `getrusage` and its resident peak since `exec` from `/proc/self/status`. Built with `--features heap`, each line also reports the child's heap allocations and peak heap bytes.

- `latency-1`, `latency-8` and `latency-64` send one message at a time over one, eight and 64 connections to echo threads.
- `throughput-1` and `throughput-64` stream bytes both ways over one and over 64 connections.
- `hop` sends a value from the caller's thread to a task on the loop and back through two `channel::mpsc` queues; the `tokio` runtime runs on a thread of its own.
- `spawn` runs rounds of a thousand tasks that each yield once and report back.
- `connect` opens and drops connections one after another.
- `timers` runs rounds of a thousand tasks, each sleeping until one of eight deadlines and reporting back.
- `idle` holds a runtime with nothing to do and reports its threads.
- `setup` starts a runtime, connects once and exchanges one message, the floor to subtract from the others.
