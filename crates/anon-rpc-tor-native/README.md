# anon-rpc-tor-native

`anon-rpc-tor-native` runs the first-party sans-I/O Tor client,
`anon_rpc_tor::client::Client`, on the poll loop. It's the native Tor seam
behind `AnonRpcWorker::tor` in `anon-rpc`. The crate depends only on
first-party crates; `cargo tree -e normal -p anon-rpc-tor-native` lists no
third-party crate.

## Use it

Start a driver on a poll-loop `Net`, bootstrap it, and open streams:

```rust,ignore
let net: Arc<dyn Net> = Arc::new(Runtime::start(config)?);
let tor = Tor::start(net, Config::tor_network(), Dirs::platform()?)?;
tor.bootstrap().await?;
let stream = tor.connect("ethereum-rpc.publicnode.com", 443).await?;
```

The handle's methods:

| Method | What it does |
| --- | --- |
| `Tor::start(net, config, dirs)` | Spawns the driver with file storage under `dirs` and the link TLS of `tls-client-floor`. |
| `Tor::start_with(net, config, storage, transport)` | Spawns the driver with the storage and link transport you give it. The simulation uses this. |
| `isolated()` | A handle with a fresh isolation key. Its streams never share a circuit with another key's. A handle isolated from the one `start` returned owns its key; a handle isolated from that one shares its owner. A handle whose key couldn't be drawn, because the entropy source failed, owns nothing; its opens fail, and a handle isolated from it owns its own key. |
| `isolation()` | The handle's isolation key, or `None` when its draw failed. |
| `boot_waiting()` | While the client has no usable directory, the failure that its bootstrap is retrying after; otherwise `None`. |
| `bootstrap()` | Resolves when the client has a usable directory, or with the failure that blocked it. A second call after a failure starts again. |
| `events()` | Progress text, spans, `Ready`, and `Blocked` with its failure. On the handle that `start` returned, the spans are every span the client and the driver record. On an isolated handle, they are the client-wide spans, such as bootstrap, storage and directory fetches, and those of the keys its owner opened streams on, onion descriptor fetches included. The spans of other owners' keys, those the client attributes to no key, and those of the parts all owners share are left out: channels, guard reports, the reset of the circuit build timeouts, and the driver's `net` spans. Circuit spans carry no circuit id, which is numbered across the whole client. A handle that owns nothing gets the client-wide spans only. |
| `connect(host, port)` | A `TorStream`, a poll-loop `ByteStream`, to `host:port` or to a `.onion` service. |
| `recover()` | Moves every state file that exists, `guards` and `build-times`, aside to `<name>.<n>`, whichever one failed to load, and returns a message per move. It returns `None` when another process holds the state lock, on a disk error, when no free `<name>.<n>` is left, or when the recover queue is full. |
| `ended()` | Whether the driver has ended, because its task panicked, its loop shut down or `close` finished. A shared client's owner checks it to retire a dead client. |
| `close()` | Starts the writes of any state still waiting, then ends the driver when they finish or after `FLUSH_MS_MAX`. Pending opens and bootstraps resolve with `Failure::Closed` at once, and later commands are refused with it. Dropping every handle does the same. |

`Failure` carries the client's `Kind`. `Failure::tor_kind()` names it as Arti's
`ErrorKind` does, and `anon-rpc` fills `torKind` from it. `anon-rpc` also reads
`is_storage()` and `is_obsolete()`. It doesn't call `is_corrupted_state()`; it
compares the `torKind` name instead.

A read or write on a `TorStream` that the exit refused before `CONNECTED`
fails with `NetError::Failed` and the kind's name. After `CONNECTED`, a stream
that the client ended with a Tor error fails with `NetError::Reset`.
`TorStream::end_kind()` gives the `Kind` that ended a failed stream.
`TorStream::is_connected()` says whether the stream read `CONNECTED`, and
`ByteStream::answered()` gives the same answer to code that holds a
`dyn ByteStream`.

`Dirs::platform()` puts state in `anon-rpc/tor-state` under the platform's
local data directory and the directory cache in `anon-rpc/tor-cache` under its
cache directory. `Dirs::under(data_root, cache_root)` uses the same folders
under the roots you give it.

## How the driver works

One task owns everything: the client, its sockets, the dials in flight, the
timer and the storage requests. The handle talks to that task through a bounded
`channel` mailbox. The task shares nothing, so the crate needs neither locks
nor globals. Each turn polls the mailbox, the dials, the sockets, storage, the
timer and the streams. It feeds what it found to the client, then carries out
the client's outputs:

| Client output | What the driver does |
| --- | --- |
| `Connect` | `Net::connect`, then `Connected` or `ConnectFailed`. The client wraps the socket in link TLS. `CONNECT_MS_MAX` bounds the connect, the TLS and the link handshake together. |
| `Send`, `Close` | Queue bytes on the socket, or drop it. |
| `WakeAt` | Replace the timer. When it fires, the client gets a `Tick`. |
| `Load`, `Store` | Ask storage, then feed `Loaded` or `Stored` with a typed error. |
| `Progress`, `Span` | Publish an event to every subscriber, or a span to the subscribers that see it. |
| `Opened`, `Data`, `Ended` | Hand the stream to the caller and move its bytes. |
| `Bootstrapped`, `Failed` | Resolve the bootstraps and opens that wait on them. |

Time comes from `Net::now_ms` and `Net::unix_time_s`. The client's seed, the
isolation keys and the storage nonce come from `Net::fill_entropy`. The
crate's `clippy.toml` bans every other clock, entropy source and thread spawn,
so the simulation sees every input.

A caller that drops a `TorStream` releases its client stream.

The driver paces every stream from its first pass, as Arti does. It reports a
chunk to the client as read once the chunk enters the stream's channel, so the
client sends a stream SENDME or an XON only as the caller reads, and an XOFF
once the bytes unread pass the consensus's XOFF limit. The cells already in
flight after an XOFF still arrive, and they wait in the stream's backlog. A
slow reader never holds back a circuit SENDME, so the other streams on its
circuit keep moving.

The backlogs of all streams together hold at most `BACKLOG_BYTES_MAX`
(32 MiB). One stream fits beside it the highest XOFF limit the consensus
allows (10,000 cells of 488 bytes) and a congestion window of about 57,000
cells in flight; at today's limit of 500 cells, about 66,000. Past the bound
the driver ends the stream that has held bytes the longest with
`Kind::Internal`, as the spec's out-of-memory rule asks, and keeps the
others.

The client hands over a stream's bytes a cell at a time. The driver joins the
cells a pass delivers into one chunk of up to 64 KiB, and hands the chunk to
the stream's channel at the end of the pass. The reader then wakes once per
pass, not once per cell, and the channel holds `STREAM_CHUNKS_MAX` chunks. The
driver builds a span event only when something subscribes to events.

A writer waits for room. The client holds up to 1 MiB of unsent data per
stream and ends a stream that would pass it. A stream starts with credit for
a whole outbox, so a small call never waits for a grant. Past that, the driver
grants write credit up to the room left in the stream's outbox, over a channel
of `CREDITS_QUEUED_MAX` grants. `poll_write` takes at most its credit and returns
`Pending` at none, and the next grant wakes it. A writer that has credit
leaves no waker behind, so a kept connection doesn't hold its last caller's
task until a `SENDME` arrives. The shared command mailbox
holds no more than a stream's credit, so a slow upload doesn't hold up another
stream, its own reads or a close.

## Storage

The client's guard and build-time state lives in the state directory and
its directory documents in the cache directory. A store writes a staging file
named after the target and a nonce, syncs it, renames it over the target and
syncs the directory. A crash at any point leaves either the old file or the new
one whole. On Windows the store skips the directory sync, because std has no
handle to sync a directory through. On Apple systems the store skips both syncs, as Arti's
`tor-persist` 0.49 does everywhere. There std's sync is `F_FULLFSYNC`, which
cost 88 KB of logical writes per 98-byte save on APFS, against 28 KB without
it. A crash of the app still leaves one whole file. A power loss can drop the
newest write or damage the file. Build times that don't decode load as empty,
and `anon-rpc` moves damaged guard state aside with `recover()` and starts
again. The driver takes an exclusive lock on `state.lock` in
the state directory before it reads state. When another process holds the
lock, the driver reads state but doesn't write it. Before each state write it
tries the lock again, so a driver that started while an earlier one on the same
directory was closing takes over once that one ends. Arti tries the lock every
60 seconds (`tor-circmgr` 0.49 `lib.rs`).

A closing driver writes its waiting state once. It then drops its sockets and
streams, refuses commands, and waits only for those writes, for at most
`FLUSH_MS_MAX`. A state change made during an earlier write of the same file goes
out after that write finishes. The driver passes each finished write to the
client and issues only the writes it returns. A write still running at that limit is left to finish or stop on
its own; the staging file and rename keep the old file or the new one whole.
An append, which the client uses for new microdescriptors only, cuts the file
to the length the client names and writes after it, with no staging file. A
write cut short leaves a torn last entry, which the client's next load drops.

A refused read or write reaches the client as `StorageError::Permission`, and
the bootstrap fails with `Kind::FsPermissions`. A full disk reaches it as
`StorageError::Full`. The client records a `store-failed` span and keeps
running on what it holds in memory. The file storage runs on one thread of its
own, fed through a bounded queue, so a slow disk never stalls the network. The
simulation runs the same storage protocol inline.

0.4.0-beta.3's Arti keeps its files in the same directories. When the
state directory lacks a `guards` file, the first load after the lock reads
Arti's guard, build-time and directory files through the `upgrade` module
of `anon-rpc-tor`. It writes the microdescriptors at once, so the client
reads them back from the file. It serves the other files from memory and
writes them after the reply, `guards` last. It then removes Arti's directory cache
and keeps Arti's state files, so a rollback keeps its guards.
`crates/anon-rpc-tor/src/upgrade/README.md` gives the reasons.

## Bounds

Every queue, buffer and retry has a named bound in `src/bounds.rs`. Reaching a
bound returns a typed failure or ends the one stream or socket that hit it.

| Bound | Value | At the bound |
| --- | --- | --- |
| `MAILBOX_MAX` | 256 commands | Senders wait. |
| `OPENS_MAX` | 256 opens | `Failure::Full("pending opens")`. |
| `STREAMS_MAX` | 1,024 streams | `Failure::Full("streams")`. |
| `CONNS_MAX` | 32 sockets | The client gets `ConnectFailed`. |
| `CONNECT_MS_MAX` | 5,000 ms | A dial fails with `NetError::Timeout`, or a socket whose link isn't open closes. |
| `FLUSH_MS_MAX` | 2,000 ms | A closing driver ends with its last writes unfinished. |
| `CONN_OUT_BYTES_MAX` | 8 MiB per socket | The socket closes. |
| `BACKLOG_BYTES_MAX` | 32 MiB over all streams | The stream that has held bytes the longest ends with `Kind::Internal`. |
| `WRITE_BYTES_MAX` | 64 KiB per write | A write takes at most this much. |
| `STREAM_CHUNKS_MAX` | 2 chunks per stream | Further bytes wait in the stream's backlog. |
| `CREDITS_QUEUED_MAX` | 2 grants per stream | Further room joins the next grant. |
| `SUBSCRIBERS_MAX` | 64 subscribers | A new subscriber's events end at once. |
| `EVENTS_QUEUE_MAX` | 256 events per subscriber | Events for a subscriber that falls behind are dropped. |
| `OWNERS_MAX` | 4,096 isolation keys | The driver forgets the owner of the key whose last open is oldest; that key's spans reach only the handle `start` returned until its next open. The driver also forgets an owner's keys when the last of its subscriptions ends. |
| `BOOT_WAITERS_MAX` | 1,024 waiting bootstraps | `Failure::Full("bootstrap waiters")`. |
| `STORAGE_JOBS_MAX` | 32 storage jobs | A job waits for room in the storage thread's queue, and a `recover()` past 32 waiting returns `None`. |
| `SAVED_NAMES_MAX` | 1,024 names per state file | `recover()` returns `None` when `<name>.0` to `<name>.1023` are all taken. |
| `STORED_BYTES_MAX` | 64 MiB per file | The read fails with `DiskError::TooLarge`. |

`CONNECT_MS_MAX` matches the timeout Arti puts on a direct channel, which
covers the same three steps. Without it, a relay that drops the SYN holds the
bootstrap for the poll loop's connect timeout of 15 seconds. One that accepts
the connection and then stays silent holds it longer. The client
doesn't report which socket a channel opened on, so the driver credits the
client's channel `open` span to the socket whose input produced it. Feeds
never nest, which makes that attribution exact.

## Differences from Arti

- Arti holds the cells a slow reader's stream receives after an XOFF without
  a bound of its own, under its memory quota. The driver holds 32 MiB over
  all streams and then ends the stream that has held bytes the longest.

## Checks

### Simulation

`tests/sim` runs the driver under the poll loop's `sim::World` against the
relays, directory authorities and onion service of `anon-rpc-tor-sim`. Each
seed plans a run. Most runs have a fault, and every run opens on three
isolation groups, some with slow readers. An open echoes up to 200,000 bytes, enough for a slow
reader to fill a stream's channel. On a circuit without congestion control the
simulated exit sends a stream-level `SENDME` every 50 cells. Some runs add an
onion service, an idle stretch past the consensus lifetime, a restart on the
stored state, or a start from the files an older release left: valid, torn,
too large or stale.

Refresh runs serve a second, later directory after bootstrap, so the client appends
new microdescriptors to its file, and then restart on what was stored. Their
appends also run through `FileDisk` on a temporary directory, and the run fails
when it and the simulated disk end with different bytes.

The upload checks send 3 MiB on one stream beside a small call on another
isolation group, close the driver while a write waits for room, and cut every
relay link while a write waits. They also check that a stream keeps no waker
from a small write that finished.

The slow reader checks write 6 MiB on one stream and read none of it. After
the bytes in flight land, the driver must hold no more than an XOFF limit and
a circuit window, and a call beside it on the same circuit must finish. The
6 MiB then reads back whole. The crowd check gives the driver a bound of
768 KiB and leaves five streams unread in turn: the streams it ends must be
the oldest, in age order, and never the newest.

The close checks close a driver with every handle dropped, with a store held,
with an open sent during the flush, during a bootstrap, with a replacement
driver on the same directory, and with a state change during a write. The
burst checks send opens on every isolation group before bootstrap, and every
open must answer. The refusal checks read the kind of a stream that the exit
refused before `CONNECTED`.

The faults:

- Refused connects to one relay.
- A relay whose connects never complete, through the poll loop's `World::black_hole`.
- A relay that accepts connections and never answers.
- A silent relay.
- Refusals, resets and delays from the poll loop.
- A full disk.
- A state directory that refuses reads.
- Corrupt state.
- A skewed clock.
- A crash in the middle of a guard-state write.
- On a refresh, a full disk or a refused append.
- On a refresh, a power loss that cuts the microdescriptor file with none of
  the new bytes or with part of an entry.
- On a refresh, a microdescriptor file deleted while the client runs.

Each run gets one of three verdicts. It passes, it fails with a reason, or it's
inconclusive when its fault never came into play. Every committed seed must
replay to the same digest twice. The verdict checks:

- Each echo.
- Circuit isolation, from the relays' log of stream starts.
- The failure kind for each fault.
- Spans from every component.
- No isolated handle's events carry a span another handle's keys caused: for each span other than the client-wide `boot`, `client`, `fetch` (except `fetch-onion-descriptor`), `storage` and `store` spans, the groups together see no more than the handle `start` returned. No group sees a channel, `net`, guard-report or timeout-reset span, or a circuit id. A handle drawn while the entropy source fails sees only client-wide spans. Each group sees no more stream opens than the plan opened under it and, unless its event queue could have overflowed, at least one for each of its opens that connected; only the group that opened the onion connection sees onion spans.
- The stored files.
- The store failure on a full disk.
- A consensus refresh while idle.
- No connect or link handshake outlives `CONNECT_MS_MAX`.
- The restart.
- After a refresh with no failed write, the file holds every listed
  microdescriptor. The restart loads every entry stored whole, fetches none of
  them again, ends with every listed entry stored and still echoes.
- A start from an older release's files keeps its guards and dates. It
  skips the directory fetch when the cache is current and removes the old
  cache. It keeps the old state files and never reads them again.

`src/sim.rs` lists each canary with a sentence that gives the driver mistake
it arms. A committed seed must catch
every canary. A comparator check confirms that the verdict sees a changed run.

```sh
cargo test -p anon-rpc-tor-native --features sim --test sim
SIM_FROM=1000 SIM_COUNT=200 cargo test -p anon-rpc-tor-native --features sim --test sim hunt -- --ignored --nocapture
```

`SIM_CANARY` arms a canary for a hunt, `SIM_SHRINK` shrinks each failing plan
and `SIM_TRACE` prints every run. The `find_seeds` check re-picks the committed
seeds.

### Live gate

`tests/live.rs` bootstraps on the real Tor network from empty directories,
sends `eth_chainId` over an unkeyed and a keyed circuit and fetches the Tor
Project's onion site. It prints the ready time, the first request's time, the
repeat requests' times and the onion request's time.

```sh
cargo test --release -p anon-rpc-tor-native --test live -- --ignored --nocapture
```

The `native-driver-linux` and `native-driver-macos` jobs in
`.github/workflows/tor-live.yml` run it and print the peak resident set size.

### Comparison with Arti

`compare` runs one engine per process, ours or Arti's, from empty directories:
a bootstrap, a first `eth_chainId`, repeat requests on the same isolation key
and one on a new key. Each engine's requests run on the engine's own thread:
ours as a task on the poll loop, as anon-rpc's worker runs them, and Arti's on
its single-thread runtime. The repeats run in one task, as Arti's run inside
one `block_on`, so no hand-off between threads counts in the per-request
figures. Each request opens a Tor stream and an HTTPS connection and sends
`Connection: close`. Arti's rustls runs with resumption off, as `tls-stream`
always does, so both sides make a full TLS handshake and check the
certificate chain on every request.

`compare` is a workspace of its own with its own `Cargo.lock`, which holds
Arti, so the root workspace resolves no third-party crate. Its release profile
copies the root's rows for the crates it builds. To build it and run each
engine under `time` for the peak resident set size, run:

```sh
cd crates/anon-rpc-tor-native/compare
cargo build --release --locked
/usr/bin/time -l target/release/anon-rpc-tor-native-compare ours
/usr/bin/time -l target/release/anon-rpc-tor-native-compare arti
```

`COMPARE_REPEATS` sets the number of repeat requests, 5 by default and at most 1,000.
`COMPARE_TRACE` prints our driver's spans. The harness prints a mark at the
start, at the ready point, after the first request and after the repeats. On
Linux, each mark also prints every thread's CPU time and voluntary context
switches and the process's resident set size, so the repeats' CPU and wakeups
per request come out per thread. A request that succeeds only on a later host
prints the earlier hosts' errors, since an HTTP 429 doubles that request's
work.
