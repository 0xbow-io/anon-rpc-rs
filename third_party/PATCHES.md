# Patched third-party crates

## arti-client 0.47.0

`arti-client/` is `arti-client-0.47.0.crate` from crates.io (SHA-256 `43e6531f26fe6f44d71dabdc63b7845bae81547cc738aa942f0e3e482f776388`), unpacked unchanged apart from the files below. The published crate carries no licence files; its `Cargo.toml` declares `MIT OR Apache-2.0`. The root `Cargo.toml` points `arti-client` at this directory through `[patch.crates-io]`.

**Purpose.** When a Tor consensus lists a protocol this release lacks as required for clients, upstream's protocol-recommendation monitor calls `std::process::exit(1)` ([tpo/core/arti#1932](https://gitlab.torproject.org/tpo/core/arti/-/issues/1932)). A library embedded in a wallet must not end its host process. The patch records the error in the client instead. Every later bootstrap or connection attempt on that client, its isolated clients included, fails with it (`ErrorKind::SoftwareDeprecated`), and `anon-rpc` turns that into a terminal `unsupported` failure for each worker on the client. The patch adds no public API, so `anon-rpc` builds unchanged against upstream.

**Files touched.** `src/client.rs`.

**Removal.** Delete this directory, this entry and the `[patch.crates-io]` entry once an arti-client release no longer exits on this condition.
