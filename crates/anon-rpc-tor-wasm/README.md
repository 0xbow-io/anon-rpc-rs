# anon-rpc-tor-wasm

The browser side of the first-party Tor client. It builds for
`wasm32-unknown-unknown` with no third-party crates, and the
[Tor worker](../../impl/tor-worker) runs it inside the harness.

A browser can't open TCP, so the worker reaches the Tor network through a
gateway that speaks tor-js-gateway's `PROTOCOL.md` over KPS streams. The
gateway also serves the directory as one archive, which saves the client
from fetching every microdescriptor through a relay on first start. The
module checks that archive: the gateway is trusted to carry bytes,
not to vouch for them.

## Modules

| Module      | What it does                                                                                   |
| ----------- | ---------------------------------------------------------------------------------------------- |
| `driver`    | The sans-I/O state machine the worker drives: events in, actions out.                          |
| `gateway`   | Gateway addresses, the requests the driver sends and the bounded reader for each response.     |
| `head`      | A strict HTTP/1.1 response head parser for the profile in `PROTOCOL.md`.                     |
| `metadata`  | The gateway's metadata document, `/metadata.json`.                                             |
| `bootstrap` | Unpacks `/bootstrap.zip.zst`, checks the consensus signatures and matches each microdescriptor. |
| `zip`       | A reader for stored zip archives.                                                              |
| `exports`   | The module's exports, over `libs/host-glue/crates/wasm-abi`.                                   |
| `sim`       | The simulated host: gateways, storage and faults, driven from a seed.                          |

## The driver

The driver is the only state the module keeps. The worker hands it each
event with the time it happened and carries out each action it yields.
An action opens a KPS stream to a gateway, writes, closes, loads or stores
a key, sets a wake time, logs a line, or signals ready or failed. Clock, entropy, streams and
storage cross that one seam, so the simulator replaces the browser with no
change to the driver.

1. Load the stored directory. If it verifies and the consensus is still
   valid, use it.
2. Otherwise pick a gateway with the seeded DRBG, fetch `/metadata.json`
   and require the `bootstrap` capability. A gateway that says it's a
   demonstration instance is logged as a warning.
3. Fetch `/bootstrap.zip.zst`, which must carry
   `X-Decompressed-Content-Length`.
4. Unpack, check the consensus against the authority certificates, then
   match the microdescriptors, each on its own tick so each logs its own
   span.
5. Store the archive and hand the directory to the client.

A gateway that refuses, resets, times out or serves anything that fails a
check is dropped, and the driver tries the next one. Each step logs a span
with its elapsed time, so the worker log splits a boot by component.

A panic traps at the wasm edge, and the worker turns the trap into
`signalFailed` with `internal-error`.

## Where the parsers refuse more than their oracles

Each parser has a fuzz target that compares it with a third-party oracle.
Ours refuses the following inputs, which the oracle accepts:

- `head` refuses HTTP/1.0, a bare LF, empty lines before the status line,
  `Transfer-Encoding`, `Upgrade` and `101`. It refuses a repeated or
  malformed `Content-Length` or `X-Decompressed-Content-Length` and a
  status under 100. It also refuses more than 64 headers, more than four
  interim responses and heads past 16 KiB. `httparse` accepts many of these. `PROTOCOL.md` forbids most of
  them, and the rest keep the reader bounded.
- `metadata` refuses duplicate keys. `serde_json` keeps the last one.
- `zip` reads stored entries only. It refuses compression, encryption,
  Zip64, multiple disks, more than 16 entries, duplicate names, a local
  name that differs from the central one, and bytes after the comment. It
  doesn't check CRC-32: the consensus signatures and the microdescriptor
  digests already cover every byte the client uses.
- `bootstrap` refuses an archive whose response lacks
  `X-Decompressed-Content-Length`, because the zstd decoder takes its
  output length up front. It refuses an archive past 64 MiB and a packed
  body past 32 MiB.

## Checks

```sh
cargo clippy -p anon-rpc-tor-wasm --all-targets -- -D warnings
cargo clippy -p anon-rpc-tor-wasm --target wasm32-unknown-unknown -- -D warnings
cargo test --release -p anon-rpc-tor-wasm --features sim --test seeds
cd crates/anon-rpc-tor-wasm && cargo +nightly fuzz run -O gateway_head
```

The seed test replays each committed seed twice and compares digests,
then arms each canary and requires a committed seed to catch it. To hunt,
run the ignored `hunt` test with `SIM_FROM` and `SIM_COUNT`. `SIM_SHRINK`
shrinks a failing plan, `SIM_TRACE` prints the event trace, and
`find_seeds` picks new seeds for the canaries.
