# Upgrade from Arti's files

The `upgrade` module reads the state and directory cache that 0.4.0-beta.3 left behind, so the first start after an upgrade doesn't bootstrap cold. beta.3 runs Arti 0.49 in the same state and cache directories this client uses. The module is pure: the driver hands it bytes or a page source and writes what it returns.

| Arti file | What the module returns |
| --- | --- |
| `state/guards.json` | Our guard state, from the default sample, with each guard's `added_at`, `confirmed_at` and `unlisted_since` and the confirmed order. |
| `state/circuit_timeouts.json` | Our build-time state, from the histogram. |
| `dir.sqlite3` | The newest settled microdescriptor consensus's blob name, the authority certificates and the microdescriptors. |
| `dir_blobs/con_microdesc_sha3-256-*` | The consensus text, read by the driver under the name the database gives. |

## Choices

- A first-party reader reads `dir.sqlite3`. Microdescriptors are most
  of what a warm start saves: with guards and build times alone, the
  first request took longer than a cold start on the live network.
- The SQLite reader handles table b-trees in rollback-journal files
  only. It reads one page at a time from a `PageSource`, visits each
  page once, and stops at `DEPTH_MAX`, `ROWS_MAX` and
  `RECORD_BYTES_MAX`. A length in the file sizes an allocation only
  after the reader has checked it against the file's size and its bound.
- A `dir.sqlite3-journal` beside the database means a write was cut
  short. The driver then skips the cache.
- Any error means a cold start for that part. Each document goes through
  the same checks as a fresh download: the consensus by its signatures
  and lifetime, certificates by their signatures, microdescriptors by
  digest against the consensus.
- When there are more microdescriptors than `RELAYS_MAX`, only those
  listed in the newest consensus are kept.
- Guards that are disabled, have pluggable-transport targets or no IPv4
  address are dropped. The IPv6 address comes from the next consensus.
- The JSON reader accepts only what `serde_json` accepts. It refuses
  duplicate keys and lone surrogate escapes.

## The driver's part

The driver reads Arti's files once, at the first load after it takes
the state lock, and only when our `guards` file is missing. It writes
the microdescriptors at once, which keeps one copy in memory at the
peak. It serves the other files from memory, then writes them after the
client has loaded each one, with `guards` written last. After `guards` exists, the
driver never reads Arti's files again.

After the import is written, the driver removes `dir.sqlite3`,
`dir.lock` and the consensus blobs, and keeps `state/guards.json` and
`state/circuit_timeouts.json`. If someone rolls back to beta.3, Arti
fetches a new directory cache and keeps its own guards, so the
rollback doesn't pick new guards. The state files are a few kilobytes.

## Checks

- The `upgrade_import` fuzz target in `crates/anon-rpc-tor/fuzz` builds
  databases with rusqlite 0.42, the version Arti 0.49 uses. Page sizes
  run from 512 bytes to 64 KiB, and the reader must return what
  rusqlite wrote. It also feeds arbitrary and damaged bytes, and
  checks that any JSON the module accepts parses with `serde_json`.
- `path_guard` writes Arti's guard JSON and checks the imported
  sample order, dates and confirmed order.
- The driver's simulation seeds start from a valid, torn, too large or
  stale set of Arti files. See `crates/anon-rpc-tor-native/README.md`.
