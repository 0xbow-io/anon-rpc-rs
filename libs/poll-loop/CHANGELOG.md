# Changelog

## [Unreleased]

The poll-loop library has no release, and its API might change before 0.1.0.

### Added

- `on_loop_thread`: whether the calling thread runs a loop.
- `Runtime` and `RuntimeConfig`: one network thread that implements `Net` over `kqueue` on Apple systems, `epoll` on Linux and Android, and `poll()` or `WSAPoll` elsewhere.
- `Net`, `ByteStream`, `NetError`, `Bound` and `BoxFuture`, the seam the Tor driver runs on.
- `TASKS_MAX`, `TIMERS_MAX`, `SOCKETS_MAX`, `HELPERS_MAX`, `HELPER_WAITERS_MAX`, `ADDRESSES_MAX`, `STORED_BYTES_MAX`, `KEY_BYTES_MAX` and `CONNECT_TIMEOUT_MS`, with a typed error at each bound.
- The `sim` feature: `sim::World`, a deterministic world with seeded faults, canaries and a digest of each run, and `sim::SimListener`.
- `World::set_connect_timeouts`, `PER_MILLE_MAX`, `Injected::timeouts` and the `connect-times-out-early` canary, for connects whose handshake never answers.
- `Runtime::driver` and `Driver`: a caller-side kernel queue that takes the readiness of the streams its thread polls, with `Driver::block_on`, `Driver::turn` and the queue's descriptor for another executor's reactor.
- `World::driver`, `SimDriver`, `DRIVERS_MAX` and the `driver-close-strands-wakers` and `turn-drops-an-edge` canaries.
- `World::black_hole`: connects to the address wait `CONNECT_TIMEOUT_MS` and fail with `NetError::Timeout`, as a host that drops the SYN makes the real loop do.
- `NetError::Failed`: a stream that a layer below ended with a named cause, such as a Tor error kind, so the caller can report the cause.
- `Net::spawn_host`, `HOST_TASKS_MAX` and `Bound::HostTasks`: a spawn for a host's call, which counts against 1,024 of the loop's tasks. `TASKS_MAX` is 2,048, so a host's calls and the loop's own work fit together on one loop.
- The `panic-ends-the-loop` canary: a simulated task that panics is dropped and the world goes on, as on the loop thread.
- `TURN_EDGES_MAX`, `SimDriver::pending_most` and the `turn-leaves-edges` canary.
- `Net::poll_heavy` and `HEAVY_STEPS_PER_TURN_MAX`: a task asks for one of a turn's heavy steps before a long poll, so one loop turn runs a bounded amount of CPU-heavy work. `World::set_heavy_deferrals`, `World::heavy_deferrals` and the `heavy-step-never-resumes` canary.
- `Runtime::unboxed_sleep_until_ms` and `Sleep`: a sleep that a caller holding the `Runtime` itself awaits without a heap allocation. `Net::sleep_until_ms` boxes the same future.

- `NetError::Unsent`: the connection closed before any byte of the request left, so the caller can send it again.
- `ByteStream::rest`: the caller keeps the stream with no call on it until its next write. The default does nothing.

### Changed

- `Net::load` and `Net::store` take the directory, and `RuntimeConfig` no longer has a `storage_dir`, so clients with different directories share one loop.
- The loop thread starts at the first spawn, sleep, stream or helper wait instead of in `Runtime::start`, which no longer fails for a thread that can't start; the first use that needs the thread fails instead.
- Timer generations are allocated in chunks of 64 slots at the first claim in each, instead of all `TIMERS_MAX` at once.
- On Apple systems, Linux and Android the loop and helper threads start through `pthread_create` with a 2 MiB stack instead of `std::thread::Builder`, which cost about 44,000 more instructions per thread on macOS. A panic in such a thread reports it as unnamed. They ask for a 64 KiB guard page, and a stack overflow on them no longer prints Rust's message.
- A stream polled with `Waker::noop` parks it like any other waker. The poll skipped a noop waker and kept the one parked before, but the check compared vtable addresses and never matched a noop waker made in another crate, so it only ever cost a comparison. A warm call in the `anon-rpc` bench took as many instructions with the check made to match.
- `Driver::turn` takes every edge in its queue, not only the first 64. A queue inside an edge-triggered reactor never reports the edges a turn left behind, so a burst of more than 64 ready streams on one driver hung on `kqueue`, and on `epoll` until another edge came. If more edges arrive than the bounded waits take, the turn fires the queue's user event so the reactor turns it again.

- On a kernel queue, a stream polled from a thread without a driver sends its waker to the loop through the mailbox instead of storing it under the stream's lock.
- The crate's own code takes no lock. Sleeps claim timer slots from atomic bits and send their deadlines and wakers to the loop; spawned tasks, helper waiters and, without a kernel queue, parked stream wakers reach the loop through channels; the simulated world keeps its state in cells of its thread.

- With a kernel queue, `connect` runs on the loop instead of a helper thread, and a connect still in progress can return `Full(Bound::Timers)`.
- `resolve` returns an IP address literal without a helper thread.
- A read or write that got `EAGAIN` makes no further system call in that direction until the loop reports the socket ready.
- A read or write that returns fewer bytes than it asked for watches the socket at once, without one more call that only gets `EAGAIN`.
- A turn runs the tasks woken during it before it polls the kernel again.

### Fixed

- Dropping the last handle of an idle runtime ends its loop thread. Before, the thread waited in the kernel until the process ended.
- A dropped sleep no longer wakes the loop at its deadline.
- A simulated task spawned while its `World` drops takes a fresh slot and drops before the world ends. The world kept the free list of the tasks it had dropped, so the spawn found a stale slot and panicked, and a task it took then dropped after the world's state and panicked there.
- A sleep first polled after its deadline from another thread returns ready. It read the time the loop last saw, which can be stale once the loop sleeps past a deadline, and claimed a timer instead.
- Every call that waits for a helper gets one. A finishing helper wakes every waiter and empties their queue, but a waiter that lost the next free helper took itself for still queued and never woke again, so with more than `HELPERS_MAX` lookups at once some never returned.
