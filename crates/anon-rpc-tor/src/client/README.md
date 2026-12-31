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
| `mdfetch`   | Microdescriptor batches: lanes over open directory circuits, hedging and the background backlog.       |
| `netdir`    | The relay view built from the consensus and microdescriptors, and the path views over it.              |
| `chan`      | Channels: connect, link handshake, clock skew from `NETINFO`.                                          |
| `pad`       | Channel padding: the idle timer of each channel that carries user circuits.                            |
| `circ`      | Circuit build hop by hop, build-time tracking, congestion-control negotiation, circuit `SENDME` cells. |
| `stream`    | Application streams, pending requests, isolation, stream flow control.                                 |
| `onion`     | Onion connections: descriptor fetch, rendezvous, introduction and the joined circuit.                  |
| `store`     | Loading and storing guard state, build-time state and the directory cache.                             |
| `progress`  | Bootstrap status text in the form Arti's `bootstrap_events` writes it.                                 |
| `span`      | Per-component spans with their elapsed time.                                                           |
| `transport` | The TLS transport: the real `tls-client` link or the simulator's.                                      |

## Choices

- Each implicit state machine is a typestate. Bootstrap moves through
  `Idle`, `Loading`, `FetchConsensus`, `FetchCerts`, `FetchMicrodescs`,
  `Ready`, `Waiting` and `Blocked`. A circuit is `Waiting`, `Building`
  or `Built`. A fetch is `AwaitCircuit`, `AwaitConnected` or `Reading`. A channel is
  `Connecting` or `Linked`, and a stream is `Connecting`, `Open` or
  `Ended`. An onion connection is `Describing` until a descriptor
  decodes and `Introducing` until RENDEZVOUS2 joins its circuit. Each transition consumes the state it leaves and returns the
  elapsed time, which becomes a span.
- Every table has a named bound and a typed error: channels, circuits,
  streams, pending requests, fetches, outputs and retries. Peer-sent
  lengths never size an allocation. A response is capped before it's
  decoded, and the zstd decoder grows its guess up to the cap. A zstd
  answer may hold up to 64 frames, skippable ones included, as Arti's
  multi-member decoder reads it, and the cap covers the whole answer.
- A channel's link TLS holds one record of output until the client
  takes it. A write into a full record returns 0 and the cells wait in
  the channel's plain outbox, so a full record is back-pressure, not a
  failed channel. Each flush seals and sends every waiting record, up
  to the 1 MiB plain outbox. A burst, such as the `CREATE2` cells of
  every circuit waiting on a new channel, goes out in one pass.
- An open that finds no built circuit for its isolation key and port
  waits on a building circuit launched for that key and port, as Arti
  and C tor do. It launches one only when none is building. It never
  waits on an unisolated preemptive circuit, which the first stream to
  begin on it claims for its own key. If that circuit fails,
  every open waiting on it counts an attempt and the first launches
  the next. At most 1,024 opens wait, the stream table's bound, because
  a first screen puts about 420 calls on one key. The opens past a
  circuit's 256 streams launch the next circuit for their key once the
  shared one is built. Arti bounds waiting requests only by memory.
- An open makes at most `OPEN_ATTEMPTS_MAX` (16) circuit attempts within
  its 60 seconds, Arti's `request_max_retries` and `request_timeout`
  (`tor-circmgr` 0.49 `config.rs`). After a circuit is destroyed or its
  channel fails, the open waits `RELAUNCH_WAIT_MS` (1 second) plus a
  random part up to `RELAUNCH_JITTER_MS` (2 seconds) before the next
  launch. That is the range of Arti's first retry delay, 1 second to
  3 times it (`tor-basic-utils` `retry.rs`), and each open draws its
  own, so opens that lose one channel together don't relaunch in the
  same tick. After a build timeout it launches at once, as Arti does.
  An open whose `BEGIN` can't be sent counts an attempt, closes that
  circuit and waits the same way.
  The open's error carries the kind of the worst loss, ranked as Arti
  ranks the errors of one request (`tor-circmgr` 0.49 `err.rs`
  `severity`). An open held while the bootstrap waits on a failure
  counts that failure as a loss. An outage that ends just before the
  open's 60 seconds then reports `TorAccessFailed`, not the timeout of
  the circuit launched in the last moment.
- Two spare exit circuits for port 443 are kept as Arti's preemptive
  builder keeps them (`tor-circmgr` 0.49 `lib.rs` and `mgr.rs`
  `get_or_launch`). Each look launches the missing ones, and a spare
  whose launch or build fails launches again on its own schedule: the
  guards' next retry time when every guard is down, otherwise Arti's
  `RetryDelay` from 1 second. A spare stops after 16 tries or 60
  seconds, Arti's `request_max_retries` and `request_timeout`. The next
  look comes 10 seconds after a look ends with a built spare or no
  failure, and after a `RetryDelay` from 10 seconds when it built
  nothing and failed. A start whose guard channel fails while its
  spares build launches again 1 second later, not at the next look.
  The first retry delay is exactly 1 second, Arti's first value, and
  draws no randomness.
- Every 10 seconds during a look, the client replaces a spare that a
  stream took. Arti's look waits on its pending spare and launches
  nothing more, so on a path that stalls, a new open whose own circuit
  stalls too waits out its 60 seconds. The new spare can serve that
  open sooner. A start with no failure launches the same circuits as
  before.
- A build is timed from its `CREATE2`, as Arti times it from the moment
  the channel is open (`tor-circmgr` `build.rs`). The estimate learns the
  time from that start to each hop's completion, and the close and
  abandon limits run on the same clock. A circuit still waiting for its
  channel is closed after `CHANNEL_WAIT_MS_MAX`, the 60-second fallback.
  A one-hop directory circuit gets a sixth of the three-hop limits, as
  Arti's `timeout_scale` gives it. A stored estimate faster than the
  network can then time out every fallback, and the bootstrap starts
  again on channels that are already open.
- An exit build that passes the close limit counts as a timeout, which
  the client reports as a `timeout` span with the hops it built, and
  stops taking new opens. The opens waiting on it launch another
  circuit. The build goes on until the abandon limit, as Arti's double
  timeout does.
  A late build that finishes becomes an ordinary circuit for its key
  and port, and any open waiting for that key and port takes it. With
  no open waiting, it stays under the usual idle rules. At most
  `LATE_CIRCUITS_MAX` (16) late builds run at once, and at most
  `LATE_PER_KEY_MAX` (2) for one isolation key; a timeout past either
  bound closes the build at once. Both bounds sit well under the 128
  circuits of `CIRCUITS_MAX`.
- An exit or rendezvous circuit takes new streams for ten minutes after
  its first one, as in Arti. It is then spent, and closes at once or
  when its last stream ends. A late build that no open took is spent ten
  minutes after its launch. A channel left with no circuit closes with
  it. When the table holds `CIRCUITS_MAX` circuits, a launch first
  closes the circuit nearest its end among those with no stream and no
  open waiting on them. With none, the open waits and asks again each
  second.
- Directory requests accept `deflate, identity, x-zstd`. Arti also
  accepts `x-tor-lzma`, and a cache then sends the consensus in LZMA,
  which it prefers to zstd for stored documents. On the consensus in
  `fixtures/dir-2026-12-19`, LZMA saves 4% of the zstd size and takes
  about 25 times as long to decode, so the client leaves it out. An onion
  descriptor request is anonymized: as in Arti, it accepts only
  `deflate, identity` and refuses a zstd answer.
- The client emits `Output::Span` for each bootstrap phase, directory
  fetch, circuit hop, built circuit and opened stream. The embedding
  forwards them to its log, so a run's time splits by component without
  a tracing crate. Each span carries a `Scope`, so an embedding that
  shares one client among several callers can give each caller only
  its own spans. `Isolation` names the isolation key of the stream,
  onion connection or circuit the span is about; a circuit has one once
  a stream took it or it was launched for one. `Client` marks the spans
  of the whole client that any caller may see: bootstrap, storage,
  directory fetches, and a failure that no request caused. An onion
  descriptor fetch carries the `Isolation` of the onion connection it
  serves. `Shared` marks spans about parts that every caller shares,
  which no single caller caused: channels, guard reports and the reset
  of the circuit build timeouts. `Unattributed` marks the rest: circuit
  spans of a circuit no stream has taken yet, such as a preemptive or
  directory circuit, and the `client` `failed` span of a request. Span
  details carry no circuit id, which the client numbers across all
  callers.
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
  at most eight requests are made before the attempt gives up. Each
  answered microdescriptor batch starts the count again. A directory
  cache the client couldn't reach, guard or fallback, doesn't use up a
  request, because the client marks it down and picks another; up to
  32 such caches are forgiven in an attempt.
- An attempt that gives up waits and starts again with fresh requests
  and fallbacks, as Arti's directory manager does. As in Arti, each
  wait is drawn from 1 second up to three times the last one. After
  `Config::boot_restarts_max` restarts the bootstrap blocks with the
  last attempt's kind and detail. The next `bootstrap()` starts the
  count again. `Config::tor_network()` sets 128, Arti's count, and the
  client refuses a higher one. The browser worker sets 0: its whole
  network is one gateway, so its driver retries the next directory
  source and gateway instead of waiting on the one that failed. The one
  difference from Arti is a cap of 60 seconds on each wait, the delay
  a failed refresh uses. The client makes no more restarts than Arti
  before it gives up, though the cap brings them closer together.
  While it still tries, it's back within a minute of the network's
  return. Arti's waits keep growing, so after a long outage a host
  without a ready timeout could stay offline long after its network
  came back.
- While it waits, the status text says so and why, from the attempt
  that last ended, and `Client::boot_waiting` gives that kind and
  detail until the directory is usable. A new open doesn't cut the
  wait short. An open made before or during the wait ends 60 seconds
  after it was asked, with the last failure's kind. The fetches of an
  attempt end before its wait begins, so none outlives its attempt. A
  clock skew, an obsolete protocol list and a storage failure still
  block at once, the cases Arti treats as fatal.
- When every guard is down, an open waits and asks the guard manager
  again each second until a guard comes back or the open's 60 seconds
  run out, as Arti's circuit manager does.
- When the microdescriptor backlog is done, the client retires every
  directory circuit no fetch is using and closes each channel that is
  left with no circuit. Arti keeps such circuits until they're ten
  minutes dirty and closes a channel after 180 to 270 seconds unused;
  the client frees their buffers once bootstrap needs them no more.
- The accepted consensus text moves into its `Output::Store` and the
  client drops it, so it holds no copy after the store. The
  microdescriptor text goes the same way once it's written.
- The microdescriptor file is a log. A first start writes it whole.
  After that the client sends only new microdescriptors, as
  `Output::Append { offset_bytes }`: the host cuts the file to
  `offset_bytes` and writes the bytes there. A refresh doesn't read the
  file: the new relay view takes each microdescriptor the old one held,
  by digest, and only the rest is fetched and appended. A load ends the
  file at its last newline and drops a last entry that doesn't parse
  whole, so the next append starts a fresh entry after a torn one. An
  entry whose digest no relay lists is waste. When the waste passes
  `MD_FILE_WASTE_PERCENT_MAX` (100) percent of the live bytes, the
  refresh reads the file instead and the
  client writes it whole with only the listed entries. Each write in
  flight carries the length it leaves, so only its own reply sets the
  file's length. A failed write forgets the length, so the next write
  after a read is whole.
  Arti keeps microdescriptors in SQLite and drops those unlisted for
  some days.
- During bootstrap each state change is written at once. After it, a
  guard change is written at once, or `GUARD_WRITE_GAP_MS` (5 seconds)
  after the last guard write if that one was sooner. Build times are
  written `CBT_FLUSH_MS` (10 seconds) after the first unsaved sample, or
  when `CBT_UNSAVED_MAX` (32) samples wait. A process stopped without
  warning keeps every guard change older than 5 seconds and loses fewer
  than 32 build times, or 10 seconds of them. Mobile hosts stop apps
  without a callback, so a timer that waits for a clean exit can't keep
  guards. Arti writes both every 60 seconds and
  when its circuit manager drops (`tor-circmgr` 0.49 `lib.rs`).
  `Client::has_unsaved_state` says whether a write is waiting, and
  `Client::save_state` writes it now, for a driver that is about to
  exit.
- A first start asks three fallbacks for the consensus at once, as Arti
  opens three channels. The first copy whose stream connects sends the
  request, and the others end their streams before they ask. Their
  circuits stay open as lanes for the certificates and the
  microdescriptors.
- The client reports `Bootstrapped` when the directory can build enough
  paths by Arti's rule. That rule takes the weighted fraction of
  guards, middles and exits that have microdescriptors and multiplies
  them. The product must reach the consensus's
  `min_paths_for_circs_pct`, 60 by default, and, until the first
  directory is usable, `Config::first_paths_pct`. That is 0 except in the
  browser worker, whose first directory comes from one gateway. The native driver's
  `bootstrap()` resolves there, as Arti's `TorClient::bootstrap` does
  at a usable directory. `Client::has_open_guard_channel` says whether
  a channel to a guard in the sample has finished its handshake; the
  browser worker waits for that too before it signals ready, as tor-js
  waits for Arti's `ready_for_traffic`. The client fetches the
  rest in the background. A span named `microdescs-complete` marks the
  end, or `microdescs-deferred` when no cache answers for the
  remainder. An open that finds no path while microdescriptors are
  still arriving waits for them instead of failing.
- Microdescriptors are fetched in batches of 500, most bandwidth first,
  over up to four lanes. A lane is an open one-hop directory circuit.
  A batch takes an idle lane. With fewer than four lanes it opens a new
  one to another cache, and otherwise it shares the least-loaded lane.
  Lanes whose circuit is built come before lanes still connecting, so a
  dead cache doesn't hold a request while a live lane sits idle. The
  simulator requires the batches to use every lane built before the
  last batch went out, at most four. A lane still connecting then may
  get no request. Arti spreads nothing: each request takes any open
  directory circuit (`tor-dirclient` 0.49 `get_resource`). A
  batch still unanswered after twice the mean batch time, between half
  a second and three seconds, is asked again on the least-loaded built
  lane. The first answer wins and the other copy's stream ends.
  Digests a cache didn't answer go to the back of the queue, so they're
  asked for again after every batch not yet sent.
- A directory request other than the consensus race goes out right
  behind its `BEGIN_DIR`, without waiting for `CONNECTED`, as Arti's
  directory streams do. The consensus copies still wait, because the
  first `CONNECTED` picks the copy that asks.
- A cache that answers with none of the asked microdescriptors isn't
  counted as a failed directory guard. The batch goes back in the
  queue for another cache.
- Directory request cells count against the circuit window like any
  stream data, so the cache's circuit `SENDME` after a long run of
  requests on one lane is expected.
- The next consensus is fetched at the time Arti picks: a uniform draw
  from three quarters into the first voting interval after the
  consensus stops being fresh, over seven eighths of the time left
  before it expires. The old consensus stays in use until the new one
  and its microdescriptors are installed. A refresh that fails, or
  that finds no newer consensus, is tried again after a minute.
  During a refresh, the bootstrap status keeps describing the
  directory in use and adds the state of the next one, as Arti's does.
- Directory circuits are one hop with `CREATE_FAST`. Exit circuits go
  through the guard manager, the exit path chooser and the build-time
  estimate. Two unused exit circuits are kept ready.
- A stream to a relay-network host is announced with `Output::Opened` as
  soon as its `BEGIN` is sent, and the bytes written to it go out right
  behind the `BEGIN`, as C tor's optimistic data does. The request and
  the TLS `ClientHello` then reach the exit without waiting a round
  trip for `CONNECTED`. A refusal or a lost circuit before `CONNECTED`
  ends the stream with `Output::Ended` and the failure's kind. When an
  open channel closes, its exit and onion circuits and their streams fail
  with `CircuitCollapse`, the kind Arti gives a closed channel
  (`tor-proto` 0.49 `ChannelClosed`). A channel that never opened gives
  `TorAccessFailed`, and directory circuits keep the channel's kind. Onion
  streams still wait for `CONNECTED`. The client emits
  `Output::Connected` when a stream reads `CONNECTED`, so a host can tell
  a refusal, which the destination never saw, from a stream lost after
  the exit opened it.
- An exit gets 10 seconds to answer `BEGIN`, as in C tor. When it
  doesn't, the client ends the stream there with reason `TIMEOUT` and
  puts no new stream on that circuit. It begins the stream again on
  another circuit, within the open's 60 seconds. The stream keeps its
  `StreamId`. The bytes the driver wrote stay in its outbox until
  `CONNECTED`, so they go out again behind the new `BEGIN`.
- `STREAM_ATTEMPTS_MAX` bounds the circuits a stream tries. A stream
  that reaches it ends with `RemoteNetworkTimeout`, the kind Arti gives
  an exit that doesn't answer. A retried stream that fails later
  reports that kind too.
- An onion stream waits on its rendezvous circuit for the open's whole
  time. C tor also waits on a joined rendezvous circuit until
  `SocksTimeout`. The service answers alike on every rendezvous
  circuit, and another circuit costs a new introduction.
- `Client::outbox_room` says how many more bytes a stream's outbox
  accepts. A driver writes at most that much and waits for room,
  because a write past it ends the stream with `BadApiUsage`.
- Congestion control is requested at every ntor v3 hop that lists
  `FlowCtrl=2` when the consensus picks Vegas, as Arti requests it.
  Otherwise the circuit uses the fixed window. The last hop of a
  descriptor, introduction or rendezvous circuit runs Vegas with the
  consensus's `cc_vegas_*_onion` values, as Arti's
  `onion_circparams_from_netparams` does. After the join, a rendezvous
  circuit uses the fixed window with the service, because the client
  sends no congestion control request in `INTRODUCE1`; Arti does the
  same without its `negotiate-extensions` feature.
- Counter Galois Onion relay crypto (proposal 359) is requested at each
  hop that gets congestion control and lists `Relay=5` and `Relay=6`, as
  Arti requests it. That hop's cells use relay cell format 1 and its
  `SENDME` cells carry 16-byte tags. Other hops use tor1, and one
  circuit can mix the two. The virtual hop to an onion service and
  directory circuits built with `CREATE_FAST` stay tor1. Streams on congestion-controlled circuits use
  `XON` and `XOFF`, and streams on fixed-window circuits use stream
  `SENDME` cells. A stream held to an `XON` rate keeps a timer only
  when that rate is what stops it. After an `XOFF`, a full window or a
  full circuit, it waits for the cell that lifts the stop.
- A stream counts what it receives when the data arrives, until the
  caller sends `Input::Pace`. From then on, `paced` counts each cell
  toward the stream `SENDME` only when `Input::Read` reports that the
  reader took all of it, as Arti 0.49 counts a cell when the reader
  takes it from the stream queue (`tor-proto` `stream/raw.rs`). A
  paced stream holds at most `PACED_CELLS_MAX` (500, the stream window)
  unread cells; one more is a protocol violation. Under congestion
  control it sends `XOFF` once the unread bytes pass the `XOFF` limit,
  and `XON` with no rate limit once the reader has taken every byte, as
  Arti's `xon_xoff/reader.rs` does. Circuit `SENDME` cells still count
  on arrival. A browser reader uses pacing. In window mode a slow body
  then holds at most one stream window. Under congestion control it
  holds the `XOFF` limit plus the cells already in flight when the
  `XOFF` went out, which the circuit's `cwnd` bounds. A caller may pace
  a stream midway, as the browser worker does once 128 KiB sit unread.
  Bytes that arrived before then and are read later are clamped to what
  `paced` counted, so a `SENDME` or `XON` can go out early but never
  past what the exit allows.
- An `Input::Read` that frees no `SENDME`, `XON` or `XOFF` returns
  before the round that runs deferred work, flushes the channels and
  sets the wake time, because it changed nothing that round reads. A
  native caller reports a read for each chunk that enters a stream's
  queue, so under congestion control most reads take this path. The
  round lists its channels in a fixed array of `CHANNELS_MAX` ids, so
  an input allocates nothing it doesn't send.
- The simulator's exit holds cells per stream, as C tor does: a stream
  whose window is closed or that got an `XOFF` holds only its own
  cells. Some seeds read one 1 MB stream slowly, pacing it at open or
  once 128 KiB sit unread, and the run fails if it holds more than its
  window allows. Once that stream holds 200 KiB unread, the run opens a
  small stream on its circuit and fails if that stream takes longer
  than the link latency plus `BESIDE_SLACK_MS` (200 ms), counted from
  the first circuit `SENDME` after it opens when the circuit's window
  was shut then. Streams on one circuit take turns, one cell each, as
  Arti's `streammap.rs` queue does, so the small stream's data goes at
  the first window it shares with the slow stream's upload.
- An open checks its target before it queues, with Arti's rule
  (`arti-client` 0.49 `address.rs`), and fails at once, so no exit
  learns a local address. Port 0, and a host that is neither an IP
  address nor an RFC 1123 name of at most 253 bytes, give
  `InvalidStreamTarget`, as Arti's `is_valid_hostname` does: a trailing
  dot, an underscore, brackets around an IPv6 address and a zone index
  are all refused. The name `localhost` in any letter case, and an
  address that `to_canonical` maps into loopback, private, unspecified,
  link-local, shared (100.64.0.0/10), broadcast or multicast, or IPv6
  loopback, unspecified, unique-local, link-local or multicast, give
  `ForbiddenStreamTarget`. Like Arti, the check doesn't start a
  bootstrap, it leaves `127.1`, `0x7f.0.0.1` and other names that
  aren't IP literals to the exit, and it passes `foo.localhost`. Arti
  has `allow_local_addrs` to lift the rule; this client has no such
  switch, because a host reaches a local server with the direct
  worker. `tests/vectors/targets.txt` holds what Arti's
  `TorClient::connect` gives for 1,756 hosts, written by
  `cargo run --bin target-vectors` in `crates/anon-rpc-tor-sim/arti`.
- `BEGIN` writes its address as Arti's `BeginAddr::encode` does: an
  IPv6 address in square brackets in its shortest form, so
  `2001:DB8:0:0::1` goes as `[2001:db8::1]`, and a hostname in lower
  case, as torspec asks to avoid fingerprinting. Like Arti's
  `begin_stream`, it leaves an IPv4-mapped address such as
  `::ffff:8.8.8.8` as IPv6. The same vectors file holds the `ADDRPORT`
  Arti writes for each allowed host.
- `BEGIN` carries flags `IPV6_OKAY`, which is what Arti sends for its
  default IPv4-preferred setting. A `BEGIN` to an onion service carries
  an empty address, as Arti's does.
- An open to a `.onion` name follows Arti's `tor-hsclient`. The client
  blinds the identity for the consensus's time period and finds the
  responsible HSDirs on the ring built with the consensus's shared
  random value. It shuffles them and tries them in turn, six attempts in
  all. Each descriptor comes over a fresh four-hop circuit that ends at
  the HSDir. The client drops introduction points whose link specifiers
  or identities it can't use, as Arti does, then makes up to six
  introduction attempts over the rest in Arti's order. Each attempt keeps a three-hop
  rendezvous circuit established, builds a four-hop circuit to the
  introduction point and sends INTRODUCE1. After a successful
  INTRODUCE_ACK it waits for RENDEZVOUS2 and joins the virtual hop. A
  RENDEZVOUS2 that arrives before the INTRODUCE_ACK is held until the
  acknowledgement, as Arti's channel for it holds it. The rendezvous
  wait is three builds of a five-hop circuit plus one way over seven
  hops, as Arti estimates it. Every connection failure reports the kind
  Arti's `tor-hsclient` reports for the worst failure it saw.
- Onion circuits pick their second hop from in-memory vanguards, as
  Arti's lite vanguards do, and the joined hop runs the fixed `SENDME`
  window, as Arti's does with `negotiate-extensions` off.
- The client emits `Onion` spans for the descriptor, the established
  rendezvous point, the acknowledged introduction and the joined
  rendezvous, each with its elapsed time.
- The required client protocols are checked against Arti's supported
  list. A missing protocol blocks bootstrap with `SoftwareDeprecated`.
  The client never exits.
- A consensus outside its lifetime blocks bootstrap with `ClockSkew`
  when the channels report a skew of more than fifteen minutes, and with
  `TorDirectoryError` otherwise.
- A directory loaded from disk is judged by the local clock, so a clock
  days fast can still find it usable. A relay's link certificate lasts
  two days, so on such a clock every channel fails its certificate
  check. A channel fails with `ClockSkew` when the relay's certificates
  expired by less than the skew its `NETINFO` shows. Once
  `SKEW_RELAYS_MIN` (3) different relays have failed that way and no
  channel has opened, bootstrap blocks with `ClockSkew`, whether or not
  the directory is usable, and each open ends at once, not after its 60
  seconds. One relay that lies about the time fails only its own
  channel: the client tries the others, and after the first channel
  opens no such failure blocks bootstrap.
- On a clock days slow, the authority certificates aren't valid yet and
  are dropped, so the consensus lacks signatures. When a fetched
  certificate failed only its time check and the channels show a skew of
  more than fifteen minutes, bootstrap blocks with `ClockSkew` rather
  than waiting with `TorDirectoryError`. No certificate or signature is
  ever accepted on that account.
- Guard state that doesn't decode blocks bootstrap with
  `PersistentStateCorrupted`; build times that don't decode load as an
  empty history. A failed read maps to `FsPermissions`,
  `PersistentStateAccessFailed` or `CacheAccessFailed`. A failed write
  is logged as a span and the client goes on, as Arti does.
- A channel pads as Arti's does at its default padding level. A channel
  starts its timer when it first carries an exit, onion directory,
  introduction or rendezvous circuit, and only on link protocol 5; a
  channel that carries directory circuits alone never pads. The timer
  waits the larger of two draws of X after the last cell the channel
  sent, with X uniform from `nf_ito_low` to `nf_ito_high` (1,500 and 9,500 ms by default,
  each at most 60,000), and then sends one `PADDING` cell. It draws a
  new wait only after a padding cell, and any cell the client sends
  restarts the wait, including one queued in the tick that finds the
  padding due. Cells received don't, since each side pads its own
  direction. A consensus that sets both to 0 stops it, and one with low
  above high gets the defaults. Like Arti, the client never reads
  `nf_pad_before_usage` and sends no `PADDING_NEGOTIATE`: Arti leaves
  out the `START(0, 0)` that the defaults call for. The waits come from
  their own generator stream, so padding doesn't move the draws for
  paths and circuit IDs. An idle channel wakes the client once per
  padding cell, about every 6.8 seconds.

## Where this client differs from Arti

- Arti's padding timer checks for idleness only when its channel task
  would otherwise sleep, and after traffic it first wakes at the old
  deadline and then waits a whole new gap. This client keeps the
  deadline at the last cell sent plus the gap, as padding-spec says,
  so it never wakes for a stale deadline.
- Arti counts the build timeout and completion of every circuit it
  builds and lets each run to the abandon limit. This client counts exit
  circuits only, so the one-hop directory circuits don't pull the
  estimate down, and it closes directory and onion circuits at the close
  limit.
- Arti holds any number of circuits. This client holds `CIRCUITS_MAX`
  and closes an idle one early to stay within it.
- Arti closes a circuit no request has used 30 to 60 minutes after it
  was built. This client keeps its two spares until one is used or
  lost.
- A late build counts against `LATE_CIRCUITS_MAX` and
  `LATE_PER_KEY_MAX`. Arti bounds them only by its circuit table.
- Arti fails a stream whose exit doesn't answer `BEGIN` within its
  10-second connect timeout. This client begins the stream again on
  another circuit, as C tor does, until the open's 60 seconds run out.
- Arti waits for `CONNECTED` before a stream carries data unless the
  caller asks for an optimistic stream. This client sends a stream's
  first bytes behind its `BEGIN`, so an exit refusal surfaces after
  `Output::Opened` rather than as `Output::Failed`.
- Arti looks up an onion descriptor on the HSDir ring of whatever
  directory it holds. A ring built before every microdescriptor arrives
  lacks the relays still missing one, so the lookup can ask HSDirs that
  never got the descriptor. This client holds an onion open until the
  microdescriptor backlog is fetched or given up.
- Arti waits on a slow microdescriptor request until it times out.
  This client asks a second cache once the batch runs past twice the
  mean.
- A refresh that can't fetch every microdescriptor goes on with the
  new directory when it has enough paths. Arti keeps the old directory
  until the new one has enough paths.
- Arti keeps retrying a consensus that is outside its lifetime and
  reports `CantBootstrap`. This client stops with `ClockSkew` when the
  channels show a skew of more than 15 minutes, which is what Arti's
  bootstrap status then reports as the blockage.
- Arti builds circuits on a stored directory that is still within its
  tolerance even when every channel fails with expired certificates,
  and each request ends at its timeout. Arti estimates skew from at
  least eight channels, only for its status. This client blocks
  bootstrap with `ClockSkew` once three relays' channels have failed
  that way before any channel opened.
- Each onion connection fetches the descriptor again and starts every
  introduction point untried. Arti caches descriptors and remembers how
  each introduction point fared.
- HSDir and introduction circuits are built for one use and closed
  after it. Arti keeps prebuilt stub circuits in a pool and extends
  them to the target.
- The vanguard set lives in memory and is lost on restart. Arti stores
  it with the guard state.
- A descriptor fetch has the directory request timeout of 60 seconds
  from its start. Arti times the fetch with the round-trip estimate once
  the circuit is built.
- A relay's `CERTS` cell must hold exactly one certificate of each type
  the channel handshake checks, as tor-spec says, or the channel fails
  with `DuplicateCert` or `MissingCert`. Arti takes the first of
  duplicates.
- The RSA identity key in that cell is read as DER only.
- Ed25519 certificates and descriptor signatures are checked with
  `verify_strict`, which refuses small-order keys that Arti's check
  accepts.
