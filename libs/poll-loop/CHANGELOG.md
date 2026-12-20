# Changelog

## [Unreleased]

The poll-loop library has no release, and its API might change before 0.1.0.

### Added

- `Runtime` and `RuntimeConfig`: one network thread over `poll()` on Unix and `WSAPoll` on Windows that implements `Net`.
- `Net`, `ByteStream`, `NetError`, `Bound` and `BoxFuture`, the seam the Tor driver runs on.
- `TASKS_MAX`, `TIMERS_MAX`, `SOCKETS_MAX`, `HELPERS_MAX`, `HELPER_WAITERS_MAX`, `ADDRESSES_MAX`, `STORED_BYTES_MAX`, `KEY_BYTES_MAX` and `CONNECT_TIMEOUT_MS`, with a typed error at each bound.
- The `sim` feature: `sim::World`, a deterministic world with seeded faults, canaries and a digest of each run, and `sim::SimListener`.
