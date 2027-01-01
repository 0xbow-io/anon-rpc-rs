# anon-rpc-nox-native

`anon-rpc-nox-native` runs the first-party sans-I/O Nox client,
`anon_rpc_nox::client::Client`, on the poll loop. It reaches the Nox demo
network: ten nodes that one team runs on Arbitrum Sepolia. Treat its anonymity
as that of a demo network, not of a public mixnet. The crate depends only on
first-party crates.

## Use it

```rust,ignore
let net: Arc<dyn Net> = Arc::new(Runtime::start(config)?);
let tls = TlsConfig::mozilla()?;
let nox = Nox::start(net, tls, Config::default(), Dirs::platform()?)?;
nox.bootstrap().await?;
let stream = nox.connect("ethereum-rpc.publicnode.com", 443).await?;
```

Run your own TLS over the stream: the exit only relays bytes to `host:443`, so
TLS ends at the RPC host.

| Method | What it does |
| --- | --- |
| `Nox::start(net, tls, config, dirs)` | Spawns the driver. Directory, seed API and entry traffic go over `tls-stream` and `http1`. |
| `Nox::start_with(net, config, dirs, transport)` | Spawns the driver over the `Transport` you give it. The simulation uses this. |
| `isolated()` | A handle with a fresh isolation key. Each key gets its own `Client`: its own route, reply blocks and tunnels. |
| `bootstrap()` | Resolves when the client has a verified directory, or with the failure that blocked it. Past `BOOT_WAITERS_MAX` (64) waiting calls, it fails with `Failure::Full`. |
| `boot_waiting()` | The failure the last bootstrap ended with, if any. |
| `events()` | `Progress`, `Directory { block, eligible, from_cache }`, `Ready` and `Blocked`. |
| `connect(host, port)` | A `NoxStream`, a poll-loop `ByteStream`, through one `tunnel_v1` exit. Port 443 and DNS names only. |
| `recover()` | Clears the stored and in-memory directory and the failed exits, and drops idle clients. If opens or bootstraps are waiting, it starts a new fetch for them. |
| `ended()` | Whether the driver has ended. |
| `close()` | Refuses pending opens with `Failure::Closed`, tears down every tunnel at its exit, waits for those packets for at most `CLOSE_MS_MAX`, then ends. |

`Config::clients_max` (1 to `CLIENTS_MAX`, 8) caps the clients, one per
isolation key. At the cap, a new key closes the longest-idle client, which is
one whose streams have all ended or rest. If every client serves a stream, the
open waits for `client_wait_ms` and then fails with `ClientLimit`. An open also
waits when its client holds `TUNNELS_MAX` tunnels.

A stream rests from `ByteStream::rest` until its next write. When a client needs
room for another tunnel, it ends the stream that has rested longest, and a
stream that rests for `REST_MS_MAX` ends as well. Both end with
`NetError::Unsent`, which tells the caller that nothing written since the rest
was sent.

An open that waits for the directory also fails after `client_wait_ms`, with
`DirectoryUnavailable`. `Config::only_exit` pins every client to one exit, and
the live gate uses it.

A stream that the client ended fails its reads and writes with
`NetError::Failed` and the `Kind` name; `NoxStream::end_kind()` gives the kind.

`Dirs::platform()` keeps failed exits in `anon-rpc/nox-state` and the verified
directory in `anon-rpc/nox-cache`. Nothing else is stored.

## How the driver works

One task owns the clients, the directory, the stream slots, the HTTPS
connections and the timer, behind a bounded mailbox; it shares nothing. Each
turn reads the mailbox, finishes the boot, feeds finished HTTP exchanges to
their client, moves bytes between streams and tunnels with credit-based flow
control, and sends the packets and claims the clients ask for. Each entry keeps
up to `LANES_PER_ENTRY` kept-alive HTTPS connections.

The boot fetches the seed API's topology and asks both registry providers, in
parallel, for every member's `relayers` profile, `getNodeRole`, the count and
`topologyFingerprint` at the seed's block. `anon_rpc_nox::directory::verify`
decides. If the seed API is down, the pinned snapshot stands in for the seed and the
providers must still confirm it. If both providers are down, the cached
directory is used while it is younger than `USABLE_S`.

The driver refreshes the directory on demand, never on a timer:

- The first open after the directory is older than `REFRESH_S` (five minutes) starts a
  fetch in the background and goes ahead on the current directory.
- New clients use the new directory. A busy client finishes on the old one; an
  idle client from an old directory is replaced at its next open.
- Past `USABLE_S` (one hour), an open waits for the fetch and fails with its
  `Directory*` kind if the fetch fails. It never uses the expired directory.
- One fetch runs at a time. After a failure, opens fetch again only after
  `REFRESH_RETRY_MS` (15 s); `bootstrap()` and `recover()` fetch at once.

A refresh emits `Directory`, or `Progress` if it failed; only the first
directory emits `Ready`.

The entry nodes limit how many packets one address sends, and answer HTTP 429
above the limit. The client keeps a refused packet and sends the same bytes
again after a pause. It spaces later packets to that entry by what the entry
accepts, and sends new exchanges through another entry.

The timer wakes the driver at the earliest time a client can act or a waiting
open expires. With neither pending, the driver sets no timer and sleeps until a
command or an answer arrives.

Requests carry `Host`, `Content-Type`, `Content-Length` and `Accept` only; there
is no `User-Agent`.

## Checks

| Check | Command |
| --- | --- |
| Simulation, with canaries | `cargo test -p anon-rpc-nox-native --features sim --test sim` |
| Live gate through every exit | `cargo test -p anon-rpc-nox-native --release --test live -- --ignored --nocapture` |
| Pinned snapshot | `cargo run -p anon-rpc-nox-native --release --example pin > crates/anon-rpc-nox/src/pinned.rs` |

The simulation runs the real driver on the poll-loop simulator over the mixnet
model in `anon-rpc-nox-sim`. Its scenarios:

- A client that closes; one entry down; every entry down; every exit on the
  stored avoid list; the client limit; an open past the tunnel limit.
- A link that drops for 6 seconds, flaps for 50 ms, stalls for 12 seconds or
  stays down, and a client at its tunnel limit whose link flaps 12 times.
- Entries that refuse packets above a rate.
- Streams that rest: one that wakes, one that ends for another key, and one that
  nobody takes back.
- Quiet tunnels: a kept-alive idle stream, a finished stream that the app keeps
  and a reader that stops reading a 3 MiB reply, for five minutes. The driver
  can wake at most `QUIET_WAKES_MAX` times, and both live streams must work afterwards.
- A `recover()` during a slow boot; a directory fetch that outlasts an open's
  deadline; one more `bootstrap()` than `BOOT_WAITERS_MAX`.
- Directory changes while running: every exit gets a new key, or every exit is
  replaced; the directory source goes down at refresh time and stays down past
  `USABLE_S`; a return after four hours away, with every exit replaced.

Each canary in `sim::CANARIES` and `anon_rpc_nox::sim::DRIVER_CANARIES` is
caught by one scenario.

The live gate calls `eth_chainId`, `eth_blockNumber` and `eth_gasPrice` on one
kept TLS connection to the RPC host through each of the three exits. The demo
network is shared, so run it by hand and rarely.
