# Tor client

The `client` module is the whole Tor client as one sans-I/O state machine. The caller owns sockets, clocks, files and entropy. It passes each event in as an `Input` and carries out each `Output` the client yields. The client never reads a clock, opens a socket or touches a file, so the deterministic simulator in `anon-rpc-tor-sim` can drive it and replay any run from its seed.

```rust
use anon_rpc_tor::client::{Client, Config, Input, LinkTransport, Output};

let mut client = Client::new(Config::tor_network(), LinkTransport::new(&provider), &seed, now)?;
client.handle(Input::Bootstrap);
while let Some(output) = client.poll_output() {
    match output {
        Output::Connect { conn, address } => { /* open TCP, then Input::Connected */ }
        Output::Send { conn, bytes } => { /* write bytes */ }
        Output::Load { key } => { /* read the file, then Input::Loaded */ }
        Output::Store { key, bytes } => { /* write the file, then Input::Stored */ }
        Output::WakeAt { now_ms } => { /* send Input::Tick at that time */ }
        _ => {}
    }
}
```

## Modules

| Module      | What it does                                                                                           |
| ----------- | ------------------------------------------------------------------------------------------------------ |
| `mod`       | The `Input` and `Output` types, the configuration and the dispatch loop.                               |
| `boot`      | Bootstrap phases, consensus checks, the protocol check and the cache it stores.                        |
| `fetch`     | Directory requests over `BEGIN_DIR` streams, the HTTP head, deflate and zstd.                          |
| `netdir`    | The relay view built from the consensus and microdescriptors, and the path views over it.              |
| `chan`      | Channels: connect, link handshake, clock skew from `NETINFO`.                                          |
| `circ`      | Circuit build hop by hop, build-time tracking, congestion-control negotiation, circuit `SENDME` cells. |
| `stream`    | Application streams, pending requests, isolation, stream flow control.                                 |
| `store`     | Loading and storing guard state, build-time state and the directory cache.                             |
| `progress`  | Bootstrap status text in the form Arti's `bootstrap_events` writes it.                                 |
| `span`      | Per-component spans with their elapsed time.                                                           |
| `transport` | The TLS transport: the real `tls-client` link or the simulator's.                                      |

## Choices

- Each implicit state machine is a typestate. Bootstrap moves through
  `Idle`, `Loading`, `FetchConsensus`, `FetchCerts`, `FetchMicrodescs`,
  `Ready` and `Blocked`. A circuit is `Waiting`, `Building` or `Built`. A
  fetch is `AwaitCircuit`, `AwaitConnected` or `Reading`. A channel is
  `Connecting` or `Linked`, and a stream is `Connecting`, `Open` or
  `Ended`. Each transition consumes the state it leaves and returns the
  elapsed time, which becomes a span.
- Every table has a named bound and a typed error: channels, circuits,
  streams, pending requests, fetches, outputs and retries. Peer-sent
  lengths never size an allocation. A response is capped before it's
  decoded, and the zstd decoder grows its guess up to the cap.
- The client emits `Output::Span` for each bootstrap phase, directory
  fetch, circuit hop, built circuit and opened stream. The embedding
  forwards them to its log, so a run's time splits by component without
  a tracing crate.
- Every directory request asks the guard manager for a directory guard
  first, as Arti does. The guard manager answers with a guard from its
  sample, and the client falls back to the fallback caches only when
  the sample holds no usable directory cache. A first start has an
  empty sample, so it fetches the consensus and microdescriptors from
  the fallbacks. A client with stored guard state, and every consensus
  refresh, goes through its directory guards, so fewer relays see the
  client directly. Each response is reported back to the guard manager
  as a directory-cache success or failure.
- A fallback that fails is not asked again during that bootstrap, and
  at most eight requests are made before bootstrap fails with
  `TorDirectoryError`.
- The next consensus is fetched at the time Arti picks: a uniform draw
  from three quarters into the first voting interval after the
  consensus stops being fresh, over seven eighths of the time left
  before it expires. The old consensus stays in use until the new one
  and its microdescriptors are installed. A refresh that fails, or
  that finds no newer consensus, is tried again after a minute.
- Directory circuits are one hop with `CREATE_FAST`. Exit circuits go
  through the guard manager, the exit path chooser and the build-time
  estimate. Two unused exit circuits are kept ready.
- Congestion control is requested on the last hop when the consensus
  enables it and the exit lists `FlowCtrl=2`. Otherwise the circuit uses
  the fixed window. Streams on congestion-controlled circuits use
  `XON` and `XOFF`, and streams on fixed-window circuits use stream
  `SENDME` cells.
- `BEGIN` carries flags `IPV6_OKAY`, which is what Arti sends for its
  default IPv4-preferred setting.
- The required client protocols are checked against Arti's supported
  list. A missing protocol blocks bootstrap with `SoftwareDeprecated`.
  The client never exits.
- A consensus outside its lifetime blocks bootstrap with `ClockSkew`
  when the channels report a skew of more than fifteen minutes, and with
  `TorDirectoryError` otherwise.
- State that doesn't decode blocks bootstrap with
  `PersistentStateCorrupted`. A failed read maps to `FsPermissions`,
  `PersistentStateAccessFailed` or `CacheAccessFailed`. A failed write
  is logged as a span and the client goes on, as Arti does.

## Where this client differs from Arti

- Arti keeps retrying a consensus that is outside its lifetime and
  reports `CantBootstrap`. This client stops with `ClockSkew` when the
  channels show a large skew, which is what Arti's bootstrap status
  then reports as the blockage.
- Onion-service targets fail with `OnionServiceConnectionFailed`. The
  `onion` module has every part the client needs, but the client does
  not drive them.
