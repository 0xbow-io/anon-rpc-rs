# Congestion-control oracle

The `anon-rpc-tor-cc-oracle` crate is a copy of Arti 0.49's congestion control and stream flow control. The `congestion`, `congestion_negotiate`, and `congestion_flow` fuzz targets drive it beside the `congestion` module of the `anon-rpc-tor` crate and compare the two. Only the fuzz workspace uses it, and it isn't published.

Arti keeps this code private to `tor-proto`, so the crate copies the source files and builds them against the published `tor-async-utils`, `tor-bytes`, `tor-cell`, `tor-config`, `tor-error`, `tor-netdir`, `tor-netdoc`, `tor-rtcompat`, and `tor-units` 0.49.0 crates. Arti is Copyright (c) The Tor Project, Inc., and licensed under MIT OR Apache-2.0. The published crates carry no license files, so each copied file starts with a header that names its origin and license.

## Copied files

These files are copies of the files at the same paths under `src/` in the `tor-proto` 0.49.0 crate:

- `congestion.rs`, and `fixed.rs`, `params.rs`, `rtt.rs`, `sendme.rs`, and `vegas.rs` in `congestion/`
- `stream/flow_ctrl/params.rs` and `stream/flow_ctrl/state.rs`
- `stream/flow_ctrl/window/state.rs` and `stream/flow_ctrl/xon_xoff/state.rs`
- `util/notify.rs`

Two files are extracts:

- `circmgr.rs` holds lines 533 to 663 of `src/build.rs` in the `tor-circmgr` 0.49.0 crate: the functions that turn a consensus into circuit parameters.
- `extender.rs` holds lines 253 to 310 of `src/client/reactor/circuit/extender.rs` in the `tor-proto` 0.49.0 crate: the client's check of the relay's ntor v3 reply extensions.

`lib.rs`, `driver.rs`, and `bench.rs` aren't copies. `lib.rs` declares the module tree and stands in for the parts of `tor-proto` the copies import. `driver.rs` drives the copies the way the client reactor and stream writer in `tor-proto` do, with a clock the fuzz target sets. `bench.rs` gives the benchmark the same calls with Arti's own argument types and a clock that costs one atomic load, so the benchmark times Arti's code rather than the harness.

## Edits

The copies differ from Arti in these places:

- Every copied file and extract starts with a header that gives its origin and license, two lines long in each file except the three of `extender.rs`.
- `congestion.rs`: the `send_window` method of `CongestionControlAlgorithm` drops its `#[cfg(test)]`, `CongestionControl` gains three accessors, `state`, `is_next_cell_sendme`, and `send_window`, that the driver reads, and the `rtt` module becomes `pub(crate)` so `bench.rs` can reach the round-trip estimator. It also drops its declaration of the test-only `test_utils` module, whose file isn't copied.
- `congestion/fixed.rs` and `congestion/vegas.rs`: each `send_window` implementation drops its `#[cfg(test)]`.
- `circmgr.rs`: the extract is preceded by imports, a `Result` alias for `tor_error::Bug`, and a `CircParameters` struct that keeps only the congestion and flow-control parameters, in place of the one in `tor-proto`.
- `extender.rs`: the extract sits in an `impl NtorV3Client` block instead of the `HandshakeAuxDataHandler` trait impl, `handle_server_aux_data` becomes `pub(crate)`, and a `HopSettings` struct holds only `ccontrol`. The function body is unchanged.
- `lib.rs` defines `DrainRateRequest`, copied from `src/stream/flow_ctrl/xon_xoff/reader.rs` in `tor-proto`, instead of copying that file, and `RECV_WINDOW_INIT` and `STREAM_READER_BUFFER` with their values from `src/stream.rs`.
- `driver.rs` copies `rate_to_config` from `src/client/stream/data.rs` in `tor-proto`.
- Every `#[cfg(test)]` item is gone: Arti's `test` modules, the `test_utils` module declaration in `congestion.rs`, the `defaults_for_tests` constructors in both `params.rs` files, and `expected_tags` and `msg_counts_towards_windows` in `congestion/sendme.rs`. They need `tor-rtmock` and Arti's `congestion/test_utils.rs`, which the copy doesn't carry, and the fuzz targets don't call them.

The crate's `conflux` feature is on by default, which compiles the `cwnd` and `inflight` accessors that Arti gates behind it.

## Overflow

Arti's congestion code does 32-bit arithmetic that overflows on some fuzzed consensus values. The fuzz workspace's release profile builds this crate with overflow checks and debug assertions, and the targets catch a panic from it. The bench profile turns both off, so the benchmark times the code as Arti ships it. When the oracle panics, the target stops comparing for that input.
