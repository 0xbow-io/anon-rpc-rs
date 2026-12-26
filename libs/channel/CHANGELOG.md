# Changelog

## [Unreleased]

The channel library has no release, and its API might change before 0.1.0.

### Added

- `mpsc`, a bounded queue with any number of senders up to `SENDERS_MAX` and one receiver, polled through `Sender::poll_send` and `Receiver::poll_recv`.
- `oneshot`, one value from a `Sender` to a `Receiver` that is a future, with `Sender::poll_canceled`.
- The loom models of both, from the `privacy-pools-v2-sdk-channel` crate.
- Simulation seeds for both channels on the `poll-loop` simulated world, with canaries planted in the test's tasks and a hunt over fresh seeds.

### Changed

- Both channels share state through atomics instead of a lock. A `oneshot` allocates once. The `unsafe` code sits in one module, with a Kani proof for each block.
- `Sender::send` and `Sender::poll_send` take the sender as `&mut`. A sender keeps one waker, so two tasks that waited through one shared sender lost a wake; that no longer compiles, and a shared sender is cloned for each send that may wait. `Sender::try_send` sends without waiting through a shared sender.
- An `mpsc` channel holds its values in blocks of up to 32 cells that it allocates as values queue and keeps or frees once they're read, instead of a cell for every value its capacity allows. A new channel of capacity 1024 holds 648 B instead of 16,480 B.

### Fixed

- The last `mpsc` sender's drop no longer wakes the waker of a receiver that already dropped.
