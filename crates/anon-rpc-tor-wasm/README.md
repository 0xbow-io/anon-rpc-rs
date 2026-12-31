# anon-rpc-tor-wasm

The browser side of the first-party Tor client. It builds for
`wasm32-unknown-unknown` with no third-party crates, and the
[Tor worker](../../impl/tor-worker) runs it inside the harness.

A browser can't open TCP, so the worker reaches the Tor network through a
gateway that speaks tor-js-gateway's `PROTOCOL.md` over KPS streams. The
gateway also serves the directory as one archive, which saves the client
from fetching every microdescriptor through a relay on first start. The Tor
client checks that archive before it uses it: the gateway is trusted to
carry bytes, not to vouch for them.

## Modules

| Module      | What it does                                                                                   |
| ----------- | ---------------------------------------------------------------------------------------------- |
| `driver`    | The sans-I/O state machine the worker drives: events in, actions out.                          |
| `gateway`   | Gateway addresses, the requests the driver sends and the bounded reader for each response.     |
| `head`      | A strict HTTP/1.1 response head parser for the profile in `PROTOCOL.md`.                     |
| `metadata`  | The gateway's metadata document, `/metadata.json`.                                             |
| `bootstrap` | Unpacks `/bootstrap.zip.zst` and reads the consensus lifetime from its header.                 |
| `zip`       | A reader for stored zip archives.                                                              |
| `dirstore`  | The stored directory's keys and the microdescriptor segment chain (below).                     |
| `dirwrite`  | Orders the stored directory's writes and removals in four queues.                              |
| `client`    | Drives the Tor client in `anon-rpc-tor`: CONNECT tunnels, storage keys, calls and spans.       |
| `route`     | Puts each call on a shared HTTP/2 connection, an idle connection or a stream of its own.       |
| `http`      | One HTTP/1.1 exchange on a Tor stream, over TLS for `https`, with `http1` and `tls-client`.    |
| `mux`       | One HTTP/2 connection over TLS that carries many calls, with `http2`.                          |
| `keys`      | Gives each isolation key its number in the client.                                             |
| `known`     | The certificate chains already checked, one per isolation key and origin.                      |
| `coding`    | Decodes a gzip body as its reader makes room, and counts the encoded bytes it took.            |
| `roots`     | The Mozilla roots the TLS client trusts, a table built into the module from tls-stream's.      |
| `provider`  | The TLS provider: entropy from the host, or a fixed fill in the simulator.                     |
| `pulse`     | The check that the gateway still answers, and the hang-up when it doesn't.                     |
| `wake`      | The one wake time the module asks for: the earliest of the client's and the module's limits.   |
| `codec`     | Encodes the driver's actions for the worker.                                                   |
| `exports`   | The module's exports, over `libs/host-glue/crates/wasm-abi`.                                   |
| `sim`       | The simulated host and the simulated HTTP server, driven from a seed.                          |

## The driver

The driver is the only state the module keeps. The worker hands it each
event with the time it happened and carries out each action it yields.
An action opens a KPS stream to a gateway or hangs up on it, writes,
closes, loads, stores or removes a key, sets a wake time, logs a line,
signals ready or failed, or answers a call. Clock, entropy, streams and storage cross that one seam, so the
simulator replaces the browser with no change to the driver.

1. Load the stored directory (below) and an older version's
   `tor/bootstrap.zip` in one round, and read the consensus lifetime.
   Keep it while the client would accept the consensus: up to
   `POST_VALID_TOLERANCE_S` (3 days) after its valid-until time, Arti's
   `post_valid_tolerance`, as the native client does. A set the stored
   documents can't make falls back to the archive.
2. Pick a gateway with the seeded DRBG, fetch `/metadata.json` and require
   the `connect` capability, because every channel tunnels through it. A
   gateway that says it's a demonstration instance is logged as a warning.
3. With a stored directory, hand it to the Tor client.
4. Otherwise require the `bootstrap` capability and fetch
   `/bootstrap.zip.zst`, which must carry `X-Decompressed-Content-Length`.
   Unpack it and hand it to the Tor client.
5. The client loads the consensus, the certificates and the
   microdescriptors as its cached directory, checks the signatures and
   digests, and reports `Bootstrapped` when the directory has enough
   usable paths. The driver then calls the directory usable. A
   microdescriptor whose digest doesn't match is dropped and fetched
   again over Tor. Once the directory is usable, the driver stores the
   documents of an archive, whether a gateway served it or an older
   version stored it. Each write reads its document out of the archive
   in place, so the documents are never copied before the codec copies
   them out to the worker.
6. The driver signals ready after the directory is usable and
   `Client::has_open_guard_channel` says a channel to a guard in the
   client's sample is open. tor-js signals ready at Arti's
   `ready_for_traffic`, which also waits for a channel, so in both
   workers a call can go out at once after ready. The client starts its spare circuits when the directory is usable, so
   the guard channel is the first hop of one of them.

## The stored directory

The worker stores the documents the client keeps, as the native client and
tor-js do, under fixed keys, so the host learns nothing about the calls:

| Key | Value |
| --- | --- |
| `tor/dir/consensus` | The consensus, whole |
| `tor/dir/certs` | The authority certificates, whole |
| `tor/dir/md.0` to `tor/dir/md.7` | Microdescriptor segments (`SEGMENTS_MAX` 8) |
| `tor/dir/full` | A mark that the documents didn't fit beside the archive |

The client sees the microdescriptors as one file that it writes whole or
appends to at an offset, as the
[client README](../anon-rpc-tor/src/client/README.md) describes. IndexedDB writes
a value whole, so an append can't add to `md.0`; each append is a segment
of its own. A segment is a 28-byte header, `md1\n` then its id, the id of
the segment it follows and its offset, all `u64`, then whole
microdescriptors. `md.0` follows no segment and has offset 0. A load
takes `md.0`, then each `md.k` that follows the segment before it at the
length so far, and stops at the first that doesn't. Each page counts
its ids up in odd steps from a 64-bit start drawn from the driver's DRBG,
so a segment that outlived a page closed between two writes fails the
test and is dropped with everything after it. Ids only link segments and
are no secret.

- A whole write of the file writes `md.0` with a new id. Segments left
  after it fail the test, so it deletes nothing.
- An append is accepted only at the length the chain holds and below
  `SEGMENTS_MAX`; otherwise the client is told storage is full, forgets
  the file's length and stores no more microdescriptors on that page.
- A load that finds `FOLD_AT` (4) segments or more writes them back as
  one `md.0`, so a page always has room for 4 appends. The client's own
  waste bound, `MD_FILE_WASTE_PERCENT_MAX`, still applies to the whole.
- The chain moves only on a write that storage confirmed. The client keeps
  one microdescriptor write in flight, and the driver queues each write
  behind the one before it in its group, at most `JOBS_PER_GROUP_MAX` (4).
  The groups are the consensus, the certificates, the segments and an
  archive with its `tor/dir/full` mark.
- Certificates equal to the stored ones aren't written again.
- The documents of an archive go in this order: `md.0` and the
  certificates, then the consensus once storage has confirmed both, then
  the removal of `tor/bootstrap.zip` if an older version left one. Every
  consensus write waits for `md.0` and the certificates, the client's own
  too, so a client that lacks microdescriptors or writes the consensus
  before the page is usable leaves no consensus without them. A page
  closed or refused at any point leaves a usable archive or a complete
  set; one closed between the consensus and the removal leaves both, and
  the next page removes the archive once the set is usable.
- While a page writes an archive's set, the client's microdescriptor
  appends wait, so they can't take the room the consensus needs. They
  go out when a consensus write settles, when a write of the set fails,
  or when the page has no whole set to write. An append also waits for
  its chain's `md.0` to be stored, and once the hold ends without one,
  the client is told storage is full. A page that never becomes usable
  never sends a held append, so it leaves no segment that follows
  nothing. The set holds the archive's stored entries with one 28-byte
  segment header, less than the zip headers, so a quota that holds the
  archive and the guards and circuit-timeout state holds the set.
- Guards and circuit-timeout writes go to storage when the client asks,
  so a page that closes early or never becomes usable keeps them.
- An archive past its use goes first: the driver removes a stale or
  refused archive before the documents, since no page could use it.
- A failed write beside a usable archive stops the set there: the
  consensus is dropped, the client is told storage is full, and
  `tor/dir/full` marks the archive. A page that finds that mark beside an
  archive writes no document beside it and tells the client storage is
  full, so a quota that holds the archive but not both costs one failed
  write, not one a page. The archive serves until it goes stale, and is
  then removed first. Once storage confirms the archive's removal, the
  driver removes the mark too, so an archive that an older version stores
  later isn't taken for the one that didn't fit.
- A refused client's writes may still be in flight when the next client
  starts. That client holds each such key until its completion arrives,
  so a completion settles only the write that started it.
- A microdescriptor reload doesn't wait for segment writes, so a write
  that never settles doesn't hold back a refreshed consensus.

Nothing stored is trusted. A segment only orders bytes, and the client
judges every document it loads as if it came from the network: the
consensus by its signatures and lifetime, each microdescriptor by its
digest. A stored set without a consensus, the certificates or `md.0`
falls back to the archive, then to the gateway. A refused write reaches
the client as a full store, which costs it a refetch on a later page and
never fails a call or the bootstrap. A failed read counts as an absent
key. The worker refuses a stored value longer than
`STORED_VALUE_LEN_MAX` before it copies the value into the module, and
the driver keeps no more segment bytes than one chain can use. A boot
retry on stored documents reads the consensus and certificates from
storage again, as it does the microdescriptors.

A page that loads within the consensus's tolerance takes the stored set
even after valid-until, where the client bootstraps from it and refreshes
over Tor at once, as Arti and the native client do. The cost: until the
refresh lands, the first calls may take a relay that the authorities
dropped or marked a bad exit since that consensus. The gain: the gateway
doesn't see an archive fetch that marks a user coming back after
valid-until. C tor builds circuits only within 24 hours of valid-until.
Past the tolerance the client would refuse the consensus and fetch every
document over Tor before it is usable, so the driver fetches the
gateway's archive instead.

A gateway that serves anything that fails a check is dropped, and the
driver tries the next one. A gateway that fails in transit, one that
refuses the stream, resets it, times out or ends a body short of its
`content-length`, is tried again. Once every gateway has had its turn,
the driver waits as Arti's `RetryDelay` does, from `RETRY_DELAY_MS_MIN`
(1 s) up to three times the last wait, then tries the gateways that only
failed in transit again. The metadata and the archive each get a second
round however late their first failure comes, so a short outage costs one
round, and a gateway that answers again after one can still drop its first
archive. No other round starts past `GATEWAY_RETRY_MS_MAX` (15 s) after
the first such failure, and no start runs more than `GATEWAY_ROUNDS_MAX`
(16) rounds, `request_max_retries` for an Arti circuit. Then the start
fails with `network-error`, "no gateway could bootstrap Tor". A gateway
whose stream never opens fails after the worker's 15 s open limit, so
one such gateway is reported after two rounds, about 31 to 33 s from the
start.
Arti's `request_timeout` of 60 s gave five rounds, about 85 s. A retry fetches the
archive again from its start. A metadata exchange has
`METADATA_TIMEOUT_MS` (30 s) and an archive download
`ARCHIVE_TIMEOUT_MS` (180 s). A host timer can fire before its time, as a
`setTimeout` does. The glue's clock (`impl/tor-worker/src/clock.ts`) never
goes back, and runs on when the system clock is set back.
After any tick, a gateway exchange or a wait between rounds that is still
due later arms its timer again.

When the client refuses a directory before it is usable, the driver sets
that client aside. A refused stored directory leads to a fresh fetch, and
a refused fetched one to the next gateway, with no retry. Each step logs a
span with its elapsed time, so the worker log splits a boot by component.

## The client

Each Tor channel is a KPS stream to the gateway that served the directory,
on the worker's one KPS connection to that gateway.
The driver writes `CONNECT <relay ip:port>`, reads the response head with
the same parser, and hands the client `Connected` on a 200 and
`ConnectFailed` on anything else. Bytes then pass through unchanged. A
channel whose handshake hasn't ended `TUNNEL_STALL_MS` (10 s) after the
client asked for it is closed, as Arti closes one it reaches through a
transport, so a relay or a gateway that goes silent costs one attempt and
the client dials that guard again later. The client's guard and
circuit-timeout state goes to worker storage, and its spans go to the
worker log under their component's name. Stored guards that don't decode
count as none: the worker logs a warning, and the client chooses new
guards and writes them over the old ones. A read that fails still fails
the start, so a passing storage error never costs a user their guards.

A gateway that restarts with the same key can leave the browser's
connection up in name only: Firefox reports it connected, and every tunnel
on it stays silent. So while a call or the start waits and nothing arrives
for `SILENCE_MS_MAX` (5 s) after a write, the driver asks that gateway for
`/metadata.json` on the same connection. Any byte from the gateway settles
the question. Without one in `ANSWER_MS_MAX` (10 s), the host closes the
connection and the next tunnel dials a new one. The request goes only to
the gateway, which already sees the tunnels.

One gateway chooses what the archive holds, so the archive must carry
enough microdescriptors for `ARCHIVE_PATHS_PCT` (95) percent of paths
before the client uses it. Arti asks for the consensus's
`min_paths_for_circs_pct`, 60 by default, of microdescriptors that come
from caches it chose. At 60, a gateway could leave out relays it doesn't
run and raise its own share of the guards a new user keeps for months.
Below 95, the client fetches the missing microdescriptors from directory
caches first and chooses no guard until it has them. A stored directory
has passed that check, so it needs only Arti's share. The gateway can
still serve a consensus up to three days past its valid-until time, the
age Arti accepts.

A gateway sees the user's address and the relays that the client dials.
The client keeps its guards across networks, so a gateway can recognize
one user on several networks by them.

The client takes its randomness from the seed the worker draws once from
`crypto.getRandomValues`. The link handshakes and the HTTPS exchanges
borrow one TLS provider: a `static` that draws from the host's
`random_fill` import. The simulator passes one with a fixed fill instead.
The TLS clients borrow the provider for their whole life, so a provider
inside the driver makes the driver self-referential.

## Calls

A `fetch` call goes out on a Tor stream to the URL's host and port: its
own, an idle one, or an HTTP/2 connection it shares (below). The
module writes the request with `Host` and, when there is a body,
`Content-Length`; it drops the caller's fields that
`http1::SET_BY_CLIENT` lists, as the native client does. For
`https` it runs `tls-client` over the stream with the Mozilla roots. The
response head, each body piece and the end go back to
the worker as actions, so the response streams. The module follows no
redirects: a `3xx` reaches the caller as it is.

A call that sets neither `Accept-Encoding` nor `Range` goes out with
`Accept-Encoding: gzip`, on HTTP/1.1 and HTTP/2 alike. When the response
has a body and its `Content-Encoding` is `gzip` alone, the router decodes
the body with the `Gunzip` decoder of `http1`, as the native lanes do,
and the head it hands on lacks `Content-Encoding` and `Content-Length`. On
HTTP/2 a response has a body when its head doesn't end the stream, the
method isn't `HEAD` and the status isn't 204 or 304. A body cut inside a
member or holding a bad one fails with `protocol-error`, and one that
decodes past 1 MiB and 128 times its encoded bytes with `too-large`. A
stream reset inside a member fails with `network-error`, never as a
short body. A call that fails to decode never hands its connection on.
SPEC §9.2 states the rule.

A response body applies stream backpressure, as `SPEC.md` asks. The
worker's body queue has a 128 KiB mark, and the worker reports the bytes
its reader takes through `tor_bundle_read` in batches of 32 KiB. It sends
each report from a microtask, because `enqueue` runs `pull` at once and
the module takes the next event only after the host drains its actions.

- On a shared HTTP/2 connection a stream's window grows back only on
  those reports. A call then holds at most the stream window unread:
  128 KiB, growing to `http2::STREAM_WINDOW_BYTES_MAX` (1 MiB) as its
  reader keeps up. `http2` credits the connection window when data
  arrives, as native does, so one slow body can't stop the other calls
  on its connection.
- On HTTP/1.1 the module counts each call's unread body bytes. Past
  `UNREAD_BYTES_MAX` (128 KiB) it holds the Tor bytes back and paces the
  Tor stream, which then gives its window back only as the module hands
  held bytes on. A paced stream is closed after its call rather than
  kept idle.
- The holds of all calls together are capped at `HELD_BYTES_MAX`
  (32 MiB), native's backlog bound. In window mode the exit can't send
  past the stream window. Under congestion control, after the `XOFF` the
  cells already in flight can number up to the circuit's `cwnd`, and one
  call fits a window of about 57,000 cells beside the highest XOFF limit
  the consensus allows. Past the cap the call that has held bytes the
  longest fails with `internal`, as the spec's out-of-memory rule asks,
  and the others go on. `sim::hold::judge_crowd` leaves four HTTP/1.1
  calls unread under a cap of 1 MiB: the calls that fail must be the
  oldest, in order, and never the newest.
- A slow reader is not a silent server: an HTTP/2 connection whose
  window is closed still sends its PING after 15 s, and the server
  answers it.
- With gzip the host's reports count decoded bytes, while an HTTP/2
  stream window and a Tor stream window count the encoded bytes the
  server sent, and one encoded byte can decode to 128. The read window
  with gzip below says how the counts meet.
- The module can't tell a slow reader from a host that dropped the body.
  A body over 128 KiB that is dropped without being read or cancelled
  keeps its call slot and its stream until the worker stops. The worker
  holds the body's controller, so the stream is never collected and no
  finalizer can fire. A host that stops reading cancels the body or
  aborts the call's signal.

### The read window with gzip

`coding` decodes for both HTTP versions under one rule. The decoder takes
encoded bytes only while the call's decoded bytes that the reader hasn't
taken are at most `DECODED_ROOM_BYTES` (128 KiB). A window grows back only
by the encoded bytes the decoder took, a `Taken` that only the decoder
makes. The host's report of decoded bytes never credits an HTTP/2 stream
that carries gzip.

- **Decoded bytes held.** A step writes at most `DECODED_STEP_BYTES_MAX`
  (32 KiB) and starts only within the room, so a call holds at most
  `DECODED_HELD_BYTES_MAX` (160 KiB) decoded and unread. The decoder
  asserts it.
- **No credit past what was sent.** `Taken` counts bytes the decoder
  consumed, and the decoder asserts that it consumed only bytes it was
  given. An HTTP/2 stream window so stays at most
  `http2::STREAM_WINDOW_BYTES_MAX`, and so do the encoded bytes a call
  holds.
- **No stall.** Encoded bytes wait without credit only while the decoded
  bytes unread are past the room. The reader then has more than one
  report's worth, `READ_BATCH_BYTES` (32 KiB), to take, so a report comes
  and makes room. A const assertion keeps the room at least one report.
  Bytes the decoder took are credited at once, those that decode to
  nothing, such as a member's header, included.
- **HTTP/1.1.** The Tor stream is still credited by the bytes the module
  hands to the exchange, which are encoded, and the hold still
  counts encoded Tor bytes. The pace starts when the decoded bytes unread
  pass `UNREAD_BYTES_MAX`, the same mark as the room, so the decoder holds
  at most what the exchange gave it since: one released piece and two TLS
  records. `ENCODED_HELD_BYTES_MAX` (4 MiB) caps a decoder's encoded bytes,
  with `internal`.
- **The end.** A body whose end arrives while encoded bytes wait ends
  when its reader has made room for them, and only then is a cut member
  found.

An `anonOptions.isolationKey` maps to the client's `IsolationKey`, so
calls under different keys never share a circuit. Calls without a key
share one further key. The module remembers `ISOLATION_KEYS_MAX` (4,096)
keys. The next new key clears them, and every key then starts on a fresh
circuit, as in the native worker. No key ever takes a number that another
key had. A call that fails carries `code`. An
`https` call that loses its stream before the TLS handshake ends carries
`torKind` with the client's error kind, or `RemoteStreamClosed` when the
exit closed the stream without an error. A stream lost after that, or
under a plain `http` call, carries no `torKind`, because the destination
might have the request. Each call logs one span with its stream, TLS, head and body
times. A panic traps at the wasm edge, and the worker turns the trap into
`signalFailed` with `internal-error`.

The module holds at most `CALLS_MAX` (1,024) calls at once and refuses
the next with `queue-full`. That is the Tor client's own bound on
waiting streams, so the module never refuses a call the client would
take, and the app's first wave of 420 calls fits. Each call holds about
42 KB at the peak of its handshake, measured with the test server's half
included, so a full table holds at most about 43 MB. Channels tunnel
through the gateway, at most `TUNNELS_MAX` (64) of them, twice the
client's own channel bound; a call never takes a tunnel of its own.

An `https` call whose exit answered `CONNECTED` and whose TLS handshake
hasn't ended 30 s later fails with code `timeout` and `torKind`
`RemoteNetworkTimeout`, the native client's rule. The wait for the first
byte after the handshake is left to the harness's `callTimeoutMs`, as the
native client leaves it to the host's call timeout. The worker keeps one
timer, so the module asks for the earlier of the limit's wake time and the
client's.

The module takes the time only from the events it's handed, so the spans
of a step that runs inside one call read 0 ms. The worker times each call
into the module and logs any that runs 5 ms or longer, which shows how long the
client spends checking the directory.

An `https` call checks the server's certificate path once per isolation
key and origin, as the native client does. Each exchange verifies through
`known::Chains` of `tls-client-floor` with an `OriginMemo` bound to its
isolation key, host and port. The memo's partition is the isolation key,
so a chain checked under one key never matches under another. A chain
that passes the path check is recorded at once, so the other handshakes of
a burst find it, and every handshake still checks the server's signature.
The module keeps at most `KNOWN_CHAINS_MAX` chains, one per isolation key
and origin, and drops the oldest past that.

A connection whose response ended by its framing waits for the next call
to the same isolation key and origin, at most `IDLE_MAX` of them for
`IDLE_AGE_MS`. Before it waits, its TLS client frees its record, message
and output buffers (`Client::release_buffers`), as an idle native
connection does, and takes them again for the next request.

A TLS session offers TLS 1.3 and TLS 1.2 in one ClientHello, with
`secp256r1` among its groups. The order of its suites and groups and its
key shares differ from a native `https` call's, so a server can tell the
two apart. An `https` body that only the end of the connection frames is
whole when the server sent `close_notify`. Without it, the exit might
have cut the body, so the call fails, as a native one does. The TLS 1.2
part is `Client::with_tls12`'s: ECDHE, AEAD suites and the extended
master secret. An idle TLS 1.2 connection holds more memory than a TLS
1.3 one, so the simulator gives each its own bound.

### HTTP/2

Calls to one isolation key and origin share an HTTP/2 connection when
the server picks `h2`, with the native client's rules:

- A call alone at its origin offers only `http/1.1`. The leader of a handshake decides
  what it offers when its hello goes out: `h2` and `http/1.1` if another
  call already waits for that origin, `http/1.1` otherwise.
- A call that finds a handshake under way for its key and origin waits
  for it instead of opening a connection of its own, at most
  `WAITERS_MAX` (64) per origin. When the server picks `h2`, the waiters
  open streams on that connection. When it picks `http/1.1`, the module
  remembers the origin as HTTP/1.1 and each waiter opens its own
  connection. A waiter whose leader failed routes again, at most
  `TURNS_MAX` (4) times.
- A handshake under way is remembered for as long as its leader call
  lives, and a shared connection for as long as it's open, so the calls
  and the connections bound them. HTTP/1.1 origins are remembered up to
  `LINKS_MAX` (64) per isolation key, the oldest of that key dropped
  first, and `HTTP1_MEMORY_MAX` (1,024) in all. Below that total, what
  one key offers and shares depends only on that key's calls.
- A shared connection takes a new call while it isn't going away, holds
  fewer than `QUEUED_MAX` waiting calls, and has heard from the server
  in the last `PING_QUIET_MS` (15 s), with calls or without. Its calls
  may have been cancelled while the server was silent, and a call that
  joined then would fail with `timeout` at the next tick, before a PING
  could be answered. The rule also covers a connection whose PING is
  unanswered, since the PING goes out only after 15 s of quiet, and a
  connection idle past `IDLE_AGE_MS` that no timer has closed yet.
  Calls past the
  server's stream limit wait on the connection and open in order.
- An HTTP/2 connection that holds a call and hears nothing for 15 s
  sends a PING; after 30 s of quiet, its calls fail with code `timeout`
  and no `torKind`, as native's do. A call that never left goes again.
- A call is sent at most twice (`RESENDS_MAX` 1). It's sent again only
  when `http2::Sent::may_send_again` allows it: the request never left
  the module, or the server reset the stream with `REFUSED_STREAM` or
  named it as unprocessed in `GOAWAY`. A call the server might have
  processed fails with no `torKind`.
- A TLS 1.2 server can send its first frames with the last message of the
  handshake. The module reads them when the connection opens, before
  the server sends more.
- After its last call, a shared connection frees its TLS buffers and
  waits like an idle HTTP/1.1 connection, for `IDLE_AGE_MS`.
- A shared connection that closes sends `GOAWAY` and then TLS
  `close_notify`, as native does. When the driver hands the network to a
  new Tor client, the old client's tunnels close with it, so nothing more
  reaches the servers.

Connections and their HTTP/2 sharing never cross an isolation key or an
origin. A `fetch` call doesn't tell the server which protocol carried it;
the call's span notes `h2` or `http/1.1`.

## Where the worker differs from Arti and tor-js

Arti decides how the Tor client behaves, and the client's own differences
are in the READMEs under `crates/anon-rpc-tor/src/`. The browser worker
adds these:

- `ready` needs a channel to a guard in the client's sample. Arti's
  `ready_for_traffic`, which tor-js waits for, counts a channel to any
  relay.
- The gateway's response head must be HTTP/1.1 with CRLF line ends and no
  `Transfer-Encoding`. The body runs to the end of the stream, and one
  shorter than its `Content-Length` counts as cut short in transit. The
  archive's response must carry `X-Decompressed-Content-Length`.
- The archive holds stored zip entries only.
- The archive must carry microdescriptors for 95% of paths, where Arti
  asks for the consensus's share, 60% by default ("The client" above).

The parsers below list every input they refuse.

## Where the parsers refuse more than their oracles

Each parser has a fuzz target that compares it with a third-party oracle.
Ours refuses the following inputs, which the oracle accepts:

- `head` refuses HTTP/1.0, a bare LF, empty lines before the status line,
  `Transfer-Encoding`, `Upgrade` and `101`. It refuses a repeated or
  malformed `Content-Length` or `X-Decompressed-Content-Length` and a
  status under 100. It also refuses more than 64 headers, more than four
  interim responses and heads past 16 KiB. `httparse` accepts many of
  these. `PROTOCOL.md` forbids most of them, and the rest keep the reader
  bounded.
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

The roots come from `libs/tls-stream/crates/tls-stream/src/roots.der`,
the one copy in the repository. `cargo xtask generate` renders it into
`src/prepared.rs`, a table of slices that `RootStore::prepared` borrows,
so a worker parses no certificate when it starts. The `roots` test
checks each row against a fresh parse of the bundle. The test in
`roots/oracle`, a workspace of its own that holds `webpki-root-certs`
and `webpki-roots`, checks the bundle octet for octet and each root's
applied name constraints.

## Checks

```sh
cargo clippy -p anon-rpc-tor-wasm --all-targets -- -D warnings
cargo clippy -p anon-rpc-tor-wasm --target wasm32-unknown-unknown -- -D warnings
cargo test --release -p anon-rpc-tor-wasm --features sim --test seeds
cargo test -p anon-rpc-tor-wasm --test roots
cargo test --manifest-path crates/anon-rpc-tor-wasm/roots/oracle/Cargo.toml --locked
cargo test --manifest-path crates/anon-rpc-tor-wasm/interop/Cargo.toml --locked --features sim --test burst
cd crates/anon-rpc-tor-wasm && cargo +nightly fuzz run -O gateway_head
cd crates/anon-rpc-tor-wasm && cargo +nightly fuzz run -O dir_segments
```

`dir_segments` loads arbitrary values from the eight segment keys and
checks that each loaded chain links, counts and measures as its headers
say. It also writes a valid chain, cuts it or forges one link, and checks
that the load stops at the first broken segment. The `fuzz` feature
lowers `MD_TEXT_LEN_MAX` to 1 KiB, so its inputs reach the length bound.

The boot seeds put the driver behind a hostile gateway: one that answers
no `CONNECT` or goes silent after it, where every tunnel must close at its
limit, a guard must be dialed again and the connection must stay, because
the gateway still answers; one that stops answering with a call waiting,
where the driver must hang up and dial again; stored guards of random bytes,
where the start must succeed on one archive; and an archive that leaves
out some guards' microdescriptors, where the client must choose no guard.
The key seeds send three times `ISOLATION_KEYS_MAX` calls and check that
no two keys ever share a number. Each burst seed also reads a body framed
by the end of the connection, with and without `close_notify`, from the
rustls peer.

Once the client is usable, each seed sends a wave of `WAVE_CALLS` (420)
calls at once, and none may be refused as busy. The seed test replays
each committed seed twice and compares digests,
then arms each canary and requires a committed seed to catch it. The
canaries named `client-` live in the Tor client; the bundle arms them
through `anon_rpc_tor::sim`. The HTTP seeds drive one exchange against a
simulated server that frames its body by length, by chunks or by close,
sends interim responses, and cuts or resets the stream. Some serve a gzip
body from `http1::sim::gzip_peer`, with a read boundary inside each header
field, several members, a cut or corrupt member or a bomb, and some calls
set their own `Accept-Encoding` or `Range`. The stall seeds
run HTTPS exchanges under one host timer that the client's wake times
share. An exit answers late, stays silent or drops the stream. Each
stalled handshake must end at its limit, and each client wake time must
be kept.

One world seed in `DROPS_ONE_IN` (3) lets a serving gateway drop its first
metadata exchange, its first archive exchange or both, by a refused
stream, a reset or a body cut short, where every other gateway fails
fast; the start must still become usable. A start that fails with
`network-error` must have asked again each gateway that failed in
transit. It must have asked a gateway that served a bad answer once a
probe, any gateway at most `GATEWAY_ROUNDS_MAX` times a probe, and
failed within the bound. When every gateway refuses or stays silent, the
start must fail within `DEAD_ROUNDS` (2) of their attempts and
`DEAD_REPORT_SLACK_MS` (20 s).
The world sim fires one timer in four 1 ms early and one in sixteen up to 2 s early, so a driver that arms a timer
once and drops it at an early tick waits on nothing.

Most world seeds draw a second page that runs on the first page's
storage. It opens in one of four windows: before the consensus is fresh,
in the refresh window, after valid-until within the tolerance, and past
the tolerance. Its plan may close the first page at a seeded write, with
or without that write landing; write a stray segment at a seeded write;
set a storage quota, one that holds the archive but not the documents
beside it, or one up to 16 KiB above the archive; fail the first page's removals; fail one read on the second
page; leave one of its writes unsettled for good; spoil one stored value
with garbage, an old tag, a truncation or a forged link; and send fewer
than `CLIENT_WRITES_MAX` client writes through `Driver::sim_client_output`.
Each page must use only stored documents it may trust, hand over the
length it loaded, write no document before the client is usable unless
the client asks or a fold runs, never append past `SEGMENTS_MAX` or
advance the chain on a failed write, never tell the client a stored
consensus or certificate is missing, answer every microdescriptor reload,
never leave the old archive beside a stored consensus unless its
removal failed, and never keep the mark after its archive is removed.
Every guards or circuit-timeout write the client asks for must reach
storage in the same event. The second page must find the archive or a
complete set wherever the first page started on a usable archive, or
fetched one with room for it and the largest guards and circuit-timeout
state the first page stored, and the documents may not fail beside the same
archive on both pages. The oracle parses segment headers with a parser
of its own.

The burst seeds in `interop`, a workspace of its own with `rustls` and
the `h2` crate's server, open up to 71 HTTPS calls at once over up to three
isolation keys and seven origins through `sim::burst::judge_burst`. Each
origin draws a server: one that picks `h2`, one that offers only
`http/1.1`, one that refuses the first stream and resets the second after
it processed it, one that sends `GOAWAY` after its first answer, one that
drops the connection after an answer, one that never answers, and one that
floods PING frames. The servers' answers reach the calls in seeded pieces
and a seeded order, so certificates arrive interleaved. Some origins
present the known chain with another key; each call there must fail its
signature check. Each call must end as its server allows, no connection
may carry two keys or two origins, no server may process a call twice,
and a call the server read must carry no `torKind`. A lone call must not
offer `h2`, and a later call must not wait on a handshake where its origin
already chose HTTP/1.1. At the first timer of the first wave, `LATE_CALLS`
more calls go out, and none may join a connection that has carried calls
in silence for `PING_QUIET_MS`; at the same moment one pending call is
cancelled. One plan in `ABANDON_ONE_IN` (4) cancels every pending call:
half of those let the timer send its PINGs first, and the late calls then
may not join a connection whose PING is unanswered; the other half cancel
before the PINGs and send the late calls just before `IDLE_AGE_MS`, when
the connection is idle but has been quiet for longer than
`PING_QUIET_MS`. One plan in `SLOW_ONE_IN` (4) answers
one call with 1.5 MiB that the host reads slowly, 8 to 16 KiB every 1 to
2 s, so the read lasts well past 30 s. Half the slow calls instead get
`HUGE_ANSWER_BYTES` (6 MiB) on a fast circuit: once paced, their Tor
stream sends `LATE_CELLS` (9,000) cells past the window, the cells in
flight after an `XOFF`, and the call must still read whole. The host reads every other body
as it arrives and reports the reads in batches of `READ_BATCH_BYTES`
(32 KiB), as the worker does. Every request goes out with
`Accept-Encoding: gzip`, and a server that sees it gzips some answers
with fixed codes and marks them with `x-sent-coded`. One call in
`CODED_ONE_IN` (4) gets a small gzip answer. Half the slow calls get a
gzip answer instead, and half the plans give one more call, read as it
arrives, a gzip answer of 64 KiB of noise, 1.5 MiB that compresses about
80 to 1, and 1.5 MiB more noise. In half the plans one more call gets
that answer cut a third of the way in by `RST_STREAM` on HTTP/2. Each
gzip answer must read whole and without `Content-Encoding` or
`Content-Length`, and the cut one must fail with a reset. A call holds at
most `DECODED_HELD_BYTES_MAX` decoded bytes unread, and at most the stream
window's 1 MiB of encoded bytes on HTTP/2 or `HTTP1_ENCODED_HELD_BYTES_MAX`
on HTTP/1.1. A seed fails when no call moves for `STILL_MS_MAX` (10 min).
A paced HTTP/1.1 stream gets no more than the Tor stream window until the
module reports reads. No call may hold more unread
bytes than its window allows, the slow call must be answered, and every
other answered call on its HTTP/2 connection must end first. No call on
an HTTP/2 connection may stay pending. Each isolation key and origin must
check the chain exactly once in a burst while they fit in `KNOWN_CHAINS_MAX`; past it, an
evicted chain is checked again, never more often than handshakes run.
Later waves take the idle connections back, and each idle connection must
hold at most `IDLE_WIRE_BYTES_MAX` (HTTP/1.1 over TLS 1.3),
`IDLE_WIRE_TLS12_BYTES_MAX` (HTTP/1.1 over TLS 1.2) or
`IDLE_SHARED_BYTES_MAX` (HTTP/2), which the test measures with a counting allocator. The
servers of a seed speak TLS 1.3, TLS 1.3 over P-256 alone, or TLS 1.2
over P-256. The `PEER_CANARIES` need a TLS peer, so these seeds catch them.

To hunt, run the ignored `hunt` test of `tests/seeds.rs` or of
`interop/tests/burst.rs` with `SIM_FROM` and `SIM_COUNT`. In `seeds.rs`,
`SIM_SHRINK` shrinks a failing plan and the ignored `find_seeds` picks new
seeds for the canaries. In `burst.rs`, `SIM_CANARY` arms one canary.
`SIM_TRACE` prints the event trace.
