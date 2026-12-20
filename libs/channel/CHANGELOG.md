# Changelog

## [Unreleased]

The channel library has no release, and its API might change before 0.1.0.

### Added

- `mpsc`, a bounded queue with any number of senders up to `SENDERS_MAX` and one receiver, polled through `Sender::poll_send` and `Receiver::poll_recv`.
- `oneshot`, one value from a `Sender` to a `Receiver` that is a future, with `Sender::poll_canceled`.
- The loom models of both, from the `privacy-pools-v2-sdk-channel` crate.
- Simulation seeds for both channels on the `poll-loop` simulated world, with canaries planted in the test's tasks and a hunt over fresh seeds.

### Changed

- Both channels share state through atomics instead of a lock. A `oneshot` allocates once, and an `mpsc` send or receive allocates nothing. The `unsafe` code sits in one module, with a Kani proof for each block.
