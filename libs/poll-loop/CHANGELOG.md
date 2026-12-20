# Changelog

## [Unreleased]

The poll-loop library has no release, and its API might change before 0.1.0.

### Added

- `Runtime` and `RuntimeConfig`: one network thread that implements `Net` over `kqueue` on Apple systems, `epoll` on Linux and Android, and `poll()` or `WSAPoll` elsewhere.
- `Net`, `ByteStream`, `NetError`, `Bound` and `BoxFuture`, the seam the Tor driver runs on.
- `TASKS_MAX`, `TIMERS_MAX`, `SOCKETS_MAX`, `HELPERS_MAX`, `HELPER_WAITERS_MAX`, `ADDRESSES_MAX`, `STORED_BYTES_MAX`, `KEY_BYTES_MAX` and `CONNECT_TIMEOUT_MS`, with a typed error at each bound.
- The `sim` feature: `sim::World`, a deterministic world with seeded faults, canaries and a digest of each run, and `sim::SimListener`.
- `World::set_connect_timeouts`, `PER_MILLE_MAX`, `Injected::timeouts` and the `connect-times-out-early` canary, for connects whose handshake never answers.
- `Runtime::driver` and `Driver`: a caller-side kernel queue that takes the readiness of the streams its thread polls, with `Driver::block_on`, `Driver::turn` and the queue's descriptor for another executor's reactor.
- `World::driver`, `SimDriver`, `DRIVERS_MAX` and the `driver-close-strands-wakers` and `turn-drops-an-edge` canaries.

### Changed

- On a kernel queue, a stream polled from a thread without a driver sends its waker to the loop through the mailbox instead of storing it under the stream's lock.
- The crate's own code takes no lock. Sleeps claim timer slots from atomic bits and send their deadlines and wakers to the loop; spawned tasks, helper waiters and, without a kernel queue, parked stream wakers reach the loop through channels; the simulated world keeps its state in cells of its thread.

- With a kernel queue, `connect` runs on the loop instead of a helper thread, and a connect still in progress can return `Full(Bound::Timers)`.
- `resolve` returns an IP address literal without a helper thread.

### Fixed

- Dropping the last handle of an idle runtime ends its loop thread. Before, the thread waited in the kernel until the process ended.
