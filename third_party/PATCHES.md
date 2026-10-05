# Patched third-party crates

## arti-client 0.47.0

`arti-client/` is `arti-client-0.47.0.crate` from crates.io (SHA-256 `43e6531f26fe6f44d71dabdc63b7845bae81547cc738aa942f0e3e482f776388`), unpacked unchanged apart from the files below. The published crate carries no licence files; its `Cargo.toml` declares `MIT OR Apache-2.0`. The root `Cargo.toml` points `arti-client` at this directory through `[patch.crates-io]`.

**Purpose.** When a Tor consensus lists a protocol this release lacks as required for clients, upstream's protocol-recommendation monitor calls `std::process::exit(1)` ([tpo/core/arti#1932](https://gitlab.torproject.org/tpo/core/arti/-/issues/1932)). A library embedded in a wallet must not end its host process. The patch records the error in the client instead. Every later bootstrap or connection attempt on that client, its isolated clients included, fails with it (`ErrorKind::SoftwareDeprecated`), and `anon-rpc` turns that into a terminal `unsupported` failure for each worker on the client. The patch adds no public API, so `anon-rpc` builds unchanged against upstream.

**Files touched.** `src/client.rs`.

**Removal.** Delete this directory, this entry and the `[patch.crates-io]` entry once an arti-client release no longer exits on this condition.

## saturating-time 0.5.0

`saturating-time/` is `saturating-time-0.5.0.crate` from crates.io (SHA-256 `a586db154f85f3faf78398c37b6792d71f99d2253d3277571e14f8a8c6e49a65`), unpacked unchanged apart from the files below. The published crate carries no licence files; its `Cargo.toml` declares `MIT OR Apache-2.0`. The root `Cargo.toml` points `saturating-time` at this directory through `[patch.crates-io]`.

**Purpose.** Arti's `tor-netdoc` computes a consensus's validity range with `SystemTime::saturating_sub`, which upstream evaluates as `checked_sub(d).unwrap_or(min_value())`. The first `min_value()` call searches for the earliest representable `SystemTime` by halving a step until `checked_sub` returns `None` at 1 ns. Windows counts `SystemTime` in 100 ns intervals and truncates a shorter step to zero, so `checked_sub` keeps returning the value it was given and the search never ends. It runs inside a process-wide `LazyLock`, so the first consensus parse spins one thread forever and every Tor client in the process stalls at bootstrap. The patch treats a step that returns the value unchanged like one that overflows, which ends the search at the clock's resolution, and computes the limit only when a saturation needs it (`unwrap_or_else`). Unix clocks have 1 ns resolution, so the limits found there are unchanged.

**Files touched.** `src/internal.rs`, `src/lib.rs` (the search, the two saturating operations, and the tests that assumed Unix's resolution and range).

**Removal.** Delete this directory, this entry and the `[patch.crates-io]` entry once a saturating-time release finds its limits on a clock coarser than 1 ns.
