# anon-rpc

Anonymized HTTP for Rust applications, over Tor, the Nym mixnet, or the Nox demo network. `AnonRpcWorker` follows the JavaScript `AnonRpcWorker` of the [anon-rpc specification](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md): construct it, optionally await `ready`, call `fetch`, pull logs, and `close`. `AnonRpcWorker::tor` sends every request over a Tor client running in your process, [`anon-rpc-tor-native`](../anon-rpc-tor-native/README.md), which is written in this repository. [Nym and Nox](#nym-and-nox) describes the other two networks, whose clients are also written here.

## Install

The crate installs from the git tag of a release of this repository:

```toml
# Cargo.toml
[dependencies]
anon-rpc = { git = "https://github.com/0xbow-io/anon-rpc-rs", tag = "v0.5.0-beta.1" }
```

## Quick start

```rust,no_run
# #[cfg(feature = "tor")]
use anon_rpc::{AnonRpcWorker, Body, Request, TorConfig};

# #[cfg(feature = "tor")]
async fn eth_block_number() -> Result<(), Box<dyn std::error::Error>> {
    // Starts bootstrapping Tor in the background and returns at once.
    let worker = AnonRpcWorker::tor(TorConfig::default());

    // Optional: fetch calls made before readiness wait for it.
    // worker.ready().await?;

    // A standard HTTP request, sent over Tor.
    let request = Request::post("https://rpc.example/")
        .header("content-type", "application/json")?
        .with_body(Body::from(
            r#"{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}"#,
        ));
    let response = worker.fetch(request).await?;
    let body = response.into_body().bytes().await?;
    println!("{}", String::from_utf8_lossy(&body));

    worker.close(); // fails anything still in flight with `closed`
    Ok(())
}
# fn main() {}
```

The futures run on any executor. The `eth_block_number` example in the `interop` workspace runs the quick start on a tokio runtime. To run it, replace `RPC_URL` with a JSON-RPC endpoint URL:

```sh
cargo run --manifest-path crates/anon-rpc/interop/Cargo.toml --example eth_block_number -- RPC_URL
```

`fetch` returns when the response headers arrive, and the body streams as you read it: reading the body is what reads the connection, on your thread. Dropping the `fetch` future or the response body cancels the transfer. `https` URLs are verified against the Mozilla roots inside your process, so the Tor exit sees only ciphertext; `.onion` hosts work too.

Redirects follow the Fetch standard. Set `Request::redirect` to `Redirect::Manual` or `Redirect::Error` to change the default, `Redirect::Follow`. `Response::url` is the final URL.

Failures are `anon_rpc::Error` values whose `code()` is one of the specification's error codes, such as `network-error` or `closed`. Messages this crate writes never contain request or response content.

## tower and alloy

`anon-rpc-tower` serves a worker as a `tower_service::Service` over `http::Request` and `http::Response`. `anon-rpc-alloy` provides `AnonRpcTransport`, an alloy transport, so a provider's JSON-RPC traffic goes through the worker:

```rust,ignore
let transport = anon_rpc_alloy::AnonRpcTransport::new(worker, url);
let client = alloy_rpc_client::RpcClient::new(transport, false);
let provider = alloy_provider::ProviderBuilder::new().connect_client(client);
```

## Features

Each network is a feature, and all three are on by default. With `default-features = false`, the crate leaves out all three clients and keeps everything else, and you add back the ones you want.

| Feature | Provides |
| --- | --- |
| `tor` | `AnonRpcWorker::tor` and `TorConfig` |
| `nym` | `AnonRpcWorker::nym`, `NymConfig` and `NymCover` |
| `nox` | `AnonRpcWorker::nox` and `NoxConfig` |

## Nym and Nox

`AnonRpcWorker::nym` and `AnonRpcWorker::nox` start a worker the way `tor` does, and `fetch`, `ready`, logs, pools and replacing workers are the same over each network. TLS to your RPC provider runs inside your process, so an exit sees the provider's host name and only ciphertext.

- **Nym** sends your traffic through the [Nym mixnet](https://nym.com). The client accepts a network directory only when at least two of the network's three signers signed it and every record in it matches their signature.
- **Nox** is a demo network: a testnet of 10 nodes that one team runs, so that team could link your calls to your IP address. Use it to try the network, not to protect anyone.

```rust,no_run
# #[cfg(feature = "nym")]
# fn start() {
use anon_rpc::{AnonRpcWorker, NymConfig};

let worker = AnonRpcWorker::nym(NymConfig::default());
# }
# fn main() {}
```

Both configs take `state_dir`, `cache_dir` and `max_clients`, and `NymConfig` also takes `cover`:

| Field | Nym | Nox |
| --- | --- | --- |
| `state_dir` | `anon-rpc/nym-state` in the platform's local data directory. It holds the chosen gateway and the exits that failed in the last hour. | `anon-rpc/nox-state` |
| `cache_dir` | `anon-rpc/nym-cache` in the platform's cache directory. It holds the checked network directory. | `anon-rpc/nox-cache` |
| `max_clients` | 2 on iOS and Android, 4 elsewhere, and at most 16 | 8, which is also the most |
| `cover` | `NymCover::Full` sends cover traffic at the rate that Nym recommends, whether or not a call is running. `NymCover::Reduced` sends less, which saves data and battery and makes your calls easier to tell from cover. | None: Nox has no cover traffic, so its entry node sees when you make calls. |

Workers in one process with equal configs share one client. The rest of this section describes how these networks differ from Tor:

- **Isolation.** Each isolation key gets a client of its own, with its own identity and exit, and the client's network session. A new key costs a full start, and a Nym client keeps sending cover traffic until it closes, so use one key per identity and not one per request. When `max_clients` clients are open, a new key closes the one that has been idle longest. When none is idle, the call waits. On Nym, a key that has used its client for 6 seconds sends its next calls to the queue while another key waits, so keys that never pause take turns. A Nym call fails after 60 seconds, and a Nox call after 30 seconds, with `queue-full` and the kind `ClientLimit`.
- **Idle time.** A Nym client closes 90 seconds after its last call ends, and the next call starts another. After a second key has started, the worker also keeps one Nym client ready for the next new key. That client counts toward `max_clients` and sends cover traffic for up to 90 seconds. The worker can't tell when a phone app goes to the background, so call `close` there to stop the cover traffic, and start another worker when the app returns. A connection that a Nox client keeps for a later call closes after 60 seconds.
- **Failures.** `Error::details()` carries `nymKind` or `noxKind` in place of `torKind`, and `Error::is_tor_exit_failure()` is false. As over Tor, a call whose request might have left has no kind. Neither has a Nym call whose stream was lost after the exit connected.
- **No fallback.** A call that can't use the network you chose fails. It never goes out over another network or directly.
- **Lost handshakes.** A round trip through the Nym mixnet can outlast the time that a server keeps a half-open connection, and the server then resets it. When that happens during the TLS handshake, the worker connects once more, because no byte of the request has left.
- **Hosts.** `.onion` hosts work over Tor only. A Nox exit accepts only `https` on port 443, and the worker refuses other targets itself.

The kinds are the following:

| Kind | Network | Meaning |
| --- | --- | --- |
| `DirectoryUnavailable` | Both | No directory source answered. |
| `DirectoryUntrusted` | Both | The sources disagree, or a signature or proof failed. |
| `DirectoryStale` | Both | The directory is out of date. |
| `ClockSkew` | Both | The device's clock disagrees with the network's. |
| `GatewayUnavailable`, `GatewayIdentity` | Both | The entry node didn't answer, or answered with the wrong key. |
| `CredentialsRequired` | Nym | The gateway asks for payment. |
| `ExitUnavailable`, `ExitRefused` | Both | No exit forwards traffic, or the exit's policy refuses the target. |
| `ReplyBlocksExhausted` | Both | The client ran out of the blocks that carry replies back. |
| `StreamTimeout` | Both | The stream didn't progress in time. |
| `ClientLimit` | Both | Every client is busy. |
| `RemoteHostNotFound`, `RemoteConnectionRefused`, `RemoteStreamReset` | Nym | The destination's name or address failed before the stream connected. |
| `InvalidStreamTarget` | Nym | The host name isn't valid. |
| `LocalNetworkError`, `PersistentStateAccessFailed`, `Internal` | Nym | The device's network, its storage, or the client failed. |

## Specifiers

This crate runs no worker bundles, so it has no constructor that takes a specifier address or a bundle. The browser lanes run bundles by address.

`anon_rpc::specifier` keeps the specifier read (`workerHash()` and `workerResolvers()`), the chain and hash checks, and the keccak256 hash, for tools that publish or check a specifier. The read is not anonymized: `HttpRpcProvider` posts to its URL over the plain network; implement `RpcProvider` to read the contract another way. A provider takes its parameters and returns its result as `provisional-json` values (`json::Value`). `HttpRpcProvider` writes the JSON-RPC request with sorted keys, as `serde_json` wrote it, and refuses a reply that repeats a key, which `serde_json` read as its last value.

`Error::details()` carries a failure's details (SPEC §8), plain values keyed by name, such as `torKind` from a Tor worker.

An `https` call that loses its Tor stream before the TLS handshake ends fails with `network-error` and the Tor error's name as `torKind`, or `RemoteStreamClosed` when the exit closed the stream without an error. None of the request has left by then. `Error::is_tor_exit_failure()` then returns true for a kind in `TOR_EXIT_FAILURE_KINDS`, on the native and browser lanes alike. A stream lost after the handshake fails with `network-error` and no `torKind`, because the destination might have the request. So does a plain `http` call, which writes its request right behind `BEGIN`, wherever its stream fails.

## Platform packages

The [Swift package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/swift), the [Kotlin package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/kotlin), and the [Flutter package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/flutter) bring `AnonRpcWorker` to iOS, macOS, and Android through this crate's C ABI, `anon-rpc-c-abi`. The [Node package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/node) binds the crate through a Node-API add-on. The [React Native package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/react-native) reaches the crate through the Swift and Kotlin packages.

## Isolation

One worker is one isolation group. A worker's requests reuse its HTTP connections and Tor circuits, so a server or exit can link them to each other. Two workers never share a circuit or a connection. Each thread that reads a response to its end keeps that connection for its next fetch through the same worker, so a caller on a multi-threaded executor can hold one idle connection per thread, up to 64 for each worker on each thread. Closing a worker drops the idle connections that the closing thread and the network loop hold for it, whichever of the two closes first, so a worker whose calls ran on its loop, as the C ABI and Node run them, lets its loop thread end. Any other thread that holds one drops it the next time it keeps a connection or closes a worker, or when it exits. An idle connection gives back its response and request buffers, and takes a 4 KiB response buffer again when its next response starts. When a connection is kept, it reads its socket and polls its end signal once with a waker that does nothing. That waker takes the place of the last reader's in the network loop, which otherwise keeps it until the server sends again, so a kept connection holds no finished call's task. A connection whose end signal has fired is not kept. A call that takes a kept connection reads it first, and a connection the server closed is dropped. Beside them it keeps the certificate chain whose full check last passed, for up to 16 origins and keys. A connection looks the chain up when the server's Certificate arrives and records it as soon as it passes, so the connections of a burst to one origin and key check it once. A connection to the same origin and key that presents that chain skips the path check, and still checks the server's signature. A response body dropped before its end closes its connection. Use a separate worker for each identity that must stay unlinkable, such as each wallet account.

A Tor worker also isolates by key inside one worker. The key is `anonOptions.isolationKey` (§9.3), a string of 1 to 256 bytes, in the request's `RequestFields`, which hold its forwarded entries (SPEC §9.1). Each key gets separate circuits, connections, and remembered certificate chains: requests with different keys, or with a key and without one, share none of them. The specification defines this option for every worker, and on the web the Tor worker also gives each key its own circuits and connections. A top-level `isolationKey`, where 0.4.0-alpha.6 read it, fails the request with `unsupported`. A key that is not a string of 1 to 256 bytes fails the request with `unsupported`, here and on the web. Use one key per identity, such as an account or an operation with its receipt polls. Each distinct key builds its circuits, so a key per request adds a circuit build to every request. Calls without a key share circuits across hosts, so an exit can link a worker's unkeyed calls to different hosts.

Over Tor, an `https` call whose exit sent `CONNECTED` but whose TLS handshake hasn't finished 30 seconds later fails with `timeout` and `torKind` `RemoteNetworkTimeout`, so `Error::is_tor_exit_failure()` returns true. No request byte has left by then, so a resend under a new key is always safe. Firefox gives a TLS handshake the same 30 seconds (`network.http.tls-handshake-timeout`). A direct worker has no such bound.

On the network loop, each poll of a TLS handshake takes one of the turn's heavy steps (`poll_loop::HEAVY_STEPS_PER_TURN_MAX`, one a turn), and a handshake that finds the turn's share taken waits for the next turn. Sixty handshakes at once then hold a turn for one handshake step instead of all of them, so timers and calls that are already connected on the same loop wait at most one step. A handshake polled on a caller's thread runs at once.

That bound covers the handshake only. After the request is on its way, `fetch` sets no deadline on HTTP/1.1. A slow server is legitimate and a resend is not always safe, so a server that stops sending holds the call. On HTTP/2, a connection that carries calls from more than one caller, or runs as a task, sends a PING when it hears nothing for 15 seconds, and fails its calls with `timeout` once 30 seconds pass without a byte; a server that answers the PING may take as long as it likes. A call alone on its connection has no deadline, as on HTTP/1.1. A replacing worker's `call_timeout` (`callTimeoutMs` in the specification) bounds the whole call, its response body included; on a plain worker, put the call and the read under your own timeout, which drops their future.

Every call carries exactly one `user-agent` header, its value empty, after your other headers. It replaces any `user-agent` you set, so a call does not name the library or the platform.

On the web, the Tor worker reaches Tor through a KPS gateway. A gateway is blind to content only: it sees the client's IP address, its Tor guards, and its traffic timing, and it can refuse to reach a relay.

```rust,no_run
# #[cfg(feature = "tor")]
# async fn run(worker: anon_rpc::AnonRpcWorker, rpc: &str, account: &str) -> Result<(), anon_rpc::Error> {
use anon_rpc::{Body, Request, RequestFields, Value};

let options = Value::Map(vec![("isolationKey".into(), Value::String(account.into()))]);
let request = Request::post(rpc)
    .with_body(Body::from("{}"))
    .with_fields(RequestFields(vec![("anonOptions".into(), options)]));
let response = worker.fetch(request).await?;
# Ok(())
# }
```

## HTTP/2

An `https` call alone on its origin (scheme, host and port) and isolation key stays on HTTP/1.1: its TLS hello offers `http/1.1` only, so it pays nothing for HTTP/2. The hello offers `h2` and `http/1.1` when another call to the same origin and key is waiting at the moment the hello is built. A call that arrives while the first handshake is still running waits for it instead of opening its own. A call that arrives after a lone call's hello went out, while that call still holds its connection, opens one connection that offers `h2`, and later calls wait for that one. When the server picks `h2`, every call to that origin and key shares the connection, each on its own stream. Once that connection closes, the worker remembers that calls there came in a group, and a lone call to the same origin and key offers `h2` and `http/1.1`, so a burst that follows it shares its connection instead of opening another. The memory never crosses a key or an origin, and it goes with the key's connections. A lone call to an origin with no such memory still offers `http/1.1` only. When the server picks `h2` for that lone call and the connection closes having carried only that call, the worker forgets the group, so the next lone call there offers `http/1.1` only. A host whose calls to an origin come in a group once and alone afterwards pays for one HTTP/2 connection once per origin and key. When it picks `http/1.1`, or picks nothing, the waiting calls connect each on its own connection, and the worker remembers the choice, so later calls there connect at once with `http/1.1` only. A call that finds an idle HTTP/1.1 connection busy and no handshake running opens another HTTP/1.1 connection. Each connection carries one key and one origin, even when one certificate covers several origins. `http` calls stay on HTTP/1.1.

- **Who drives it.** The call that opens a connection, or finds it idle, reads and writes it on its own task, and waits for a body of up to 64 KiB before it answers. Calls that arrive meanwhile hand their requests to that call. When it finishes with other calls still open, or with a larger body still arriving, the connection moves to a task on the network loop. While a connection has calls, its TLS session keeps its record buffers between reads. The TLS session reads straight into the connection's inbox, after any partial frame the inbox still holds, so a read allocates and copies nothing of its own. When a connection's last call leaves while its inbox is lent to a read, the TLS session swaps the inbox for a 512-byte buffer, so an idle connection keeps no 32 KiB inbox. A body piece that starts with a full 16 KiB DATA frame reserves 64 KiB at once, so a large body grows its pieces without copying them; a small body reserves only what it carries. An idle connection waits in the registry with its read, write and record buffers freed. A whole request body of up to 16 KiB is encoded with its HEADERS, and the connection flushes before every read, so a new connection's first request leaves in the same TLS write as the handshake's Finished, the preface and SETTINGS.

- **Failures.** A lost connection fails every call on it. A call goes again only when none of its request reached TLS, or when the server said it didn't process the call: `REFUSED_STREAM`, or a GOAWAY whose last stream is below the call's. It goes again once at most, and only when its body was given as bytes rather than a stream: after `REFUSED_STREAM` on the same connection if it still takes streams, otherwise on another. Any other failure goes to the caller, as on a reused HTTP/1.1 connection, and never carries a `torKind`, so `Error::is_tor_exit_failure()` is false for every call whose request might have left. A call that waited for a connection that stalled or was lost keeps the `torKind` of the stall or the loss, because none of it left. A connection whose writes fail takes no new call: calls still queued go to another connection, and calls already written fail within the stall bound, whatever the server sends. When a write fails, the connection still reads what the server sent before it closed, so a GOAWAY that arrived still counts. A connection that has heard nothing from its server for 15 seconds takes no new call, with calls or without, so a call never inherits the stall deadline of a connection that went quiet before the call arrived. Its calls may have been cancelled while the server was silent, and a call that joined then would fail with `timeout` before a PING could be answered. Calls already queued on it, those waiting for a stream included, go to another connection at once, and if its last call leaves while its PING is unanswered, it closes.
- **Cancelled calls.** A connection encodes a request only after every byte of the calls before it has gone to TLS, and hands an upload over 16 KiB at a time, so a waiting call waits for one record, not a whole body. A call dropped before it is encoded never leaves. A call dropped after its request left resets its stream at once. Dropping the call that drives a connection doesn't drop the connection: it moves to a task on the network loop and finishes the other calls. A response body ends only when the server ends it, so a body cut short by a lost connection or a closed worker reads as an error, never as complete. A body whose last byte arrived reads whole, even when the connection closes before the caller reads it. A body's pieces and its end reach the reader on two channels, so when the piece channel closes first the reader waits for the end rather than reading the body as cut short; in the simulation, half of all bodies send their end one task turn after their pieces close. When the handshake that calls wait on fails, they try again, with one of them leading the next handshake.
- **Windows.** The worker grants 128 KiB per stream and 4 MiB per connection. It returns connection window as data arrives, and a stream's window only as the caller reads that stream's body, so a body nobody reads stops only its own stream. Each time a caller has read half a stream's window, the window doubles, up to 1 MiB. A body nobody reads holds at most 128 KiB in the worker, as on HTTP/1.1, and no stream holds more than 1 MiB.
- **Limits.** The connection follows the server's stream limit, and opens up to 100 streams before the server's SETTINGS arrive. A thread's registry keeps its ways apart for each isolation key: up to 64 remembered origins for each key, dropping that key's oldest HTTP/1.1 choice first and then its oldest HTTP/2 connection, which finishes its calls and closes, and `LINKS_MEMORY_MAX` (1,024) in all, dropping from the key used least recently. At most `OPEN_MAX` (64) open HTTP/2 connections stay remembered in all; past that the oldest of the key used least recently is let go, finishes its calls and closes, and its origin is remembered as it would be after closing. Handshakes under way count apart from those: up to 64 for each key and 1,024 in all, and a call past either bound connects alone with `http/1.1`. Below those totals, what one key offers and shares depends only on that key's calls. Each call looks only at its own key's ways, which the registry keeps with the key it used last at hand. A connection with no call for 15 seconds closes, or, if it waits in the registry, is closed by the next call that finds it, which opens a new one.
- **What a server sees.** Every worker sends the same SETTINGS, connection window update, and pseudo-header order. A server can tell a worker from a browser, and can't tell one worker from another. The ALPN offer tells it whether another call to the same origin and key was waiting, which the timing of the connections shows anyway. A server that picks `h2` learns that the calls on one connection share an isolation key and origin, which it could already infer from one circuit.

The registry is per worker per thread, like idle connections, so a warm call finds its connection without a message to the network loop. The C ABI and Node run every call on the worker's loop, so they share one registry. A caller on a multi-threaded executor can open one HTTP/2 connection per thread to the same origin and key.

## Replacing workers and pools

A worker's route can stop carrying traffic without the worker failing. `AnonRpcWorker::replacing` starts a worker with your function at the first call and starts another when the route stops carrying calls, by the rule of the specification's §5.1. `WorkerPool` runs one such worker per isolation group, under a budget of live workers (§5.2):

```rust,no_run
# #[cfg(feature = "tor")]
use std::time::Duration;
# #[cfg(feature = "tor")]
use anon_rpc::{
    AnonRpcWorker, ReplacingOptions, TlsRoots, TorConfig, WorkerPool, WorkerPoolOptions,
};

# #[cfg(feature = "tor")]
async fn workers() -> Result<(), anon_rpc::Error> {
    let mut options = ReplacingOptions::default();
    options.call_timeout = Some(Duration::from_secs(90));
    let reads = AnonRpcWorker::replacing(|| AnonRpcWorker::tor(TorConfig::default()), options);

    let mut options = WorkerPoolOptions::new(4); // every worker alive, spares included
    options.spare = 1;
    options.idle_close = Some(Duration::from_secs(120));
    let roots = TlsRoots::mozilla()?; // one copy, shared by every worker the pool starts
    let start = move || AnonRpcWorker::tor_with_roots(TorConfig::default(), &roots);
    let pool = WorkerPool::new(start, options)?;
    let account = pool.group("account:0")?; // an AnonRpcWorker for this group
#   let _ = (reads, account);
    Ok(())
}
# fn main() {}
```

`AnonRpcWorker::tor` and `TlsRoots::mozilla` borrow the Mozilla roots from a table built into the binary, so a worker parses no root. `tor_with_roots` gives each worker a share of one `TlsRoots`, such as roots of your own.

`pool.group_with(key, options)` takes a `GroupOptions` whose `idle_close` and `call_timeout` replace the pool's for that group. Give a group that downloads large files a longer `call_timeout` there.

Both return an ordinary `AnonRpcWorker`, so they serve `tower` and alloy clients as any worker does. Their `accept_log` fails with `unsupported`. When the budget is spent, a group that needs a worker waits, first come, first served. The least recently used group gives up its worker to it after that worker's calls and response bodies finish, or `call_timeout` after the group gave up its place. That group's later calls then wait for a place in turn. Which traffic shares a group is yours to decide.

Closing a group's handle closes the group, also when the handle is dropped at once. A handle keeps the group it is bound to beside it, and only the pool's actor reads or writes that binding, so a handle's drop sends nothing and the pool keeps no table of handles. Handles cost the pool nothing after they are freed, however many a host frees at once. A close that reaches the actor before the handle is bound closes the group that its key names then.

A call counts its end in a tally kept with its group's worker, not in a message: a full queue can't drop the end of a call, so the pool's count of calls and its idle and drain decisions stay right. The first end after the actor last read the tallies sends it one wake. The release queue holds only that wake and retired workers, at most one for each live worker, so a release never finds it full.

They supervise each call as follows:

- **Call deadline.** `call_timeout` runs from the worker being ready to the end of the response body. A call with no response head by then fails with `timeout`, and counts against the route if it has no `isolationKey`; a body still open then fails with `timeout`, and the worker stays.
- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `Error::is_tor_exit_failure`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one may have arrived, so for a call that is not safe to repeat, set `redirect` to `manual` or `error` on the first attempt and on every resend.
- **Start failures.** A start that fails retires the worker, and the next call starts another. A Tor, Nym or Nox worker that isn't ready within `ready_timeout` fails with `timeout` and the `torKind`, `nymKind` or `noxKind` of its bootstrap's last failure, unless a `torKind` is one of an exit failure.

A failure whose `torKind` detail is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Responses that arrive before the request body ends

A server can send its response before it has read the whole request body. When a body write waits for room, the worker reads what the server sent:

- **A status of 400 or more, or a response head the worker can't parse.** The worker stops sending the body and doesn't reuse the connection. The call returns the response, or the parse error. RFC 9112 section 9.5 asks a client to watch for an error response while it sends a body, and to stop sending when the server also closes the connection. RFC 9110 section 10.1.1 asks a server that answers early to say whether it closes the connection or keeps reading. A 200 with `Connection: close` doesn't stop the send, because the server might still read the body.
- **Any other final response.** The worker keeps sending the body, because the server might go on reading it, and returns the response after the body is sent. If a later write fails, the worker returns that response instead of the error.
- **A failed write.** The worker reads what has already arrived and returns a response it finds there.

A server that answers 200, keeps the connection open and never reads the rest of the body leaves the call waiting until its deadline.

A body streamed from `Body::from_stream` follows a stricter rule when the worker waits for the stream's next piece: any final response stops the send.

## Compressed responses

A request that sets neither `Accept-Encoding` nor `Range` goes out with `Accept-Encoding: gzip`, as a browser and Android's client send it. When the response has a body and its `Content-Encoding` is `gzip` alone, the worker decodes the body as it arrives and drops `Content-Encoding` and `Content-Length` from the response, so `Response::into_body` gives the decoded bytes. A body of several gzip members decodes as one. A body that ends inside a member, or holds a bad one, fails with `ProtocolError`, and one that decodes past 1 MiB and 128 times its encoded bytes fails with `TooLarge`. The decoder holds the member's last 32 KiB and at most 16 KiB of new bytes, however long the body, and hands the caller at most 32 KiB at a time. The same holds on HTTP/1.1 and HTTP/2. On HTTP/2 the stream gets its window back as the decoder takes each piece, so a body that expands far holds the stream window of encoded bytes and the decoder's state, no more. A request that sets `Accept-Encoding` gets the response's bytes and headers as they came. The `Gunzip` decoder of `http1` does the decoding, for the browser worker too, and SPEC §9.2 states the rule.

The simulator's `encoded` seeds put a gzip peer behind the worker. Its bodies have one to three members, every header field split across two reads, and matches that reach back up to 32 KiB; some are cut short, have a bad check value, or are bombs. The seeds check the decoded bytes and headers, the errors, and that a request with its own `Accept-Encoding` or `Range` goes out as the caller wrote it.

## Driving responses on your thread

A worker that runs its own network loop hands out a `poll_loop::Driver` for the calling thread with `AnonRpcWorker::driver`. Fetches polled on that thread then take their readiness from the driver's kernel queue, so a response wakes your thread directly instead of the worker's network thread first. Run the fetch with `Driver::block_on`, or register the driver's descriptor with your executor's reactor and call `Driver::turn` whenever it is readable. A thread holds one driver, and it has to keep turning it while fetches it polled are waiting. Replacing workers, pools and workers on a shared network return `unsupported`, as does a system without `kqueue` or `epoll`.

## Directories and runtime

`TorConfig` sets the directories the Tor client uses:

- `state_dir` holds persistent state: the guards Tor chose and the circuit build times. It defaults to `<platform local data dir>/anon-rpc/tor-state`.
- `cache_dir` holds directory material that can be downloaded again. It defaults to `<platform cache dir>/anon-rpc/tor-cache`.

Where the platform has no such directory, such as Android, the default is the empty path, and starting a worker on it fails with `unsupported`; pass the directories there.

Tor workers in one process on the same pair of directories share one Tor client: one directory load, one set of guards, and one set of channels to relays. The directories are compared once made absolute, with symlinks resolved as far as they exist. On Unix, when both directories exist, a worker first looks its pair up by the device and inode of each, one `stat` apiece, and resolves the paths only when that finds no live client. A file system can give a deleted directory's inode to a new one, so a hit counts only when the live client's own directories still have that device and inode; otherwise the worker drops the alias and resolves its paths. Resolving a path asks the file system about every component, which cost about 127,000 instructions per directory on macOS. Each worker still draws its own isolation, so it builds its own circuits and streams, and it keeps its own connections, HTTP/2 connections and remembered certificate chains. Workers on other directories, and other processes, share nothing. The client runs on the network thread of the worker that started it, so it needs no async runtime of yours, and it closes when the last worker on it closes. The next worker on those directories starts a new one.

The client takes an exclusive lock on `state_dir/state.lock` and writes the state. A client in another process that finds the lock held reads the state but doesn't write it.

### How workers find the shared client

- **Where it lives.** A host can start standalone workers on threads of its own, through `AnonRpcWorker::tor`, the C ABI's `anon_rpc_worker_tor` or Node's `tor()`, and pools start their workers that way too. Such workers share no network loop, so a registry owned by a loop would miss them. The process is the only place they meet. A process-wide table, behind the one lock that this boundary forces, maps each pair of directories to a weak handle on the client's actor. The table holds no client state: the actor owns the client and its recovery, and a worker that finds a live handle sends it messages like any other. A handle whose actor has ended, because its network loop shut down or its task panicked, counts as absent, and the next worker starts a new client. A worker holds the handle, so the actor and the client end with the last worker. The table holds at most 64 pairs, and a worker on a 65th fails with `queue-full`. A process forked from one that holds a client inherits a table whose actors don't run in the child; start workers in the child only from a process that had none.
- **Starting and closing at once.** A worker registers with the actor before it asks for the client, and the actor handles both in order, so a worker that closes meanwhile can't close the client under one that is starting. When the last registered worker leaves, the actor closes the client, which saves its state, and the next request starts a new one. The actor keeps up to 4,096 workers on one client; a worker past them fails with `queue-full` before it bootstraps.
- **Corrupt state.** The actor numbers each client it hands out. The first worker to report corrupt state for a number moves the state aside, through the client, and later reports for that number do nothing; those workers bootstrap again.
- **A failed client.** A worker whose bootstrap fails, for a reason other than corrupt state or obsolete software, fails alone. It also closes the client, so that the next worker starts a new one, but only when no other worker is registered on it; a worker that closes while the client waits to retry its bootstrap does the same. A client that another worker holds stays open: the Tor client starts its bootstrap again on the next stream, so the workers on it recover from an outage on their next call. A route that went bad retires only its worker, because the replacement draws a fresh isolation on the same client.
- **A client whose driver ended.** The Tor client's driver can end under its workers, when its task panics or its loop shuts down. The actor checks the driver's state, not an error code, before each hand-out and when a worker's bootstrap fails: a client whose driver ended is retired whatever workers are registered, and the next request starts a new one. A worker whose bootstrap failed on it retries once on the new client. A worker that already holds the ended client keeps it: a standalone worker fails with `closed` from then on, and a replacing worker replaces itself on its next call and gets the new client.
- **Obsolete software.** Once a bootstrap reports that the Tor network no longer supports this client, every worker on the client fails with `unsupported`, and the process remembers it: every later Tor worker in the process fails at once with `unsupported`, without starting a client.

When the client cannot load a state file in `state_dir`, the worker moves both state files, the guards and the circuit build times, aside. Each goes to `<name>.<n>` with the first unused `n` from 0. It logs a warning that names each file it moved, and bootstraps again once. It moves files only while its client holds the state lock; otherwise, or when the next bootstrap fails too, the worker fails with `permission-denied` and `torKind` `PersistentStateCorrupted`.

## Startup time

A Tor worker starts its network thread and its bootstrap when it is made. A direct worker parks its actor and starts no thread until its first call, `ready`, log read or driver: a worker made and never used costs no thread. The first use on any thread takes the parked tasks behind a lock, which exists because hosts call from threads of their own, and spawns them; later uses read one state word. A network thread that can't start fails that use, and every later one, with `internal-error`, as a failed start did when it happened at creation.

The first start downloads the Tor directory into `cache_dir`. The download usually takes a few seconds, and up to half a minute when a directory cache is slow. Later starts reuse the cached directory and are ready in under a second.

When the Tor client finds that the device's clock is skewed, `ready` fails with `network-error`, `torKind` `ClockSkew` in `Error::details()`, and the client's description of the skew in the message. Tor cannot bootstrap until the clock is set correctly; start a new worker then.

The Tor client parses and verifies the directory in Rust, which an unoptimized build slows. Optimize dependencies in your dev profile:

```toml
[profile.dev.package."*"]
opt-level = 1
```

## Logs

`accept_log` returns the worker's log entries one at a time: bootstrap progress, readiness, failure, and close. The worker keeps up to 1,000 undelivered entries and drops the oldest first.

A worker logs the `tor.*` spans of its own isolations, onion descriptor fetches included, and the client-wide ones: bootstrap, storage and directory fetches. A worker on a shared client logs no other worker's streams, circuits or onion connections, and its circuit spans carry no circuit id, which the client numbers across workers. It doesn't log channel, guard or circuit-timeout spans, or the driver's network spans, which describe parts every worker shares. It doesn't log the spans that the client attributes to no isolation: those of a circuit that no stream has taken yet, such as a preemptive or directory circuit, and the failure span of a stream request, whose error the call returns. A client feeds up to 64 subscriptions, one for each live worker and one for each bootstrap in progress; a worker that finds them taken logs none of its client's spans and still bootstraps.

## Obsolete Tor software

When the Tor network starts requiring a protocol that this release's Tor client lacks, the worker fails with `unsupported` and a message asking you to update, and so does every later call on it. So does every other worker on the same client, and every Tor worker that the process starts later. Your process keeps running.

## Tests

The worker's tests against hyper and rustls servers, which stand in for gateways and RPC endpoints, run in `interop/`. It is a workspace of its own with its own `Cargo.lock`, so the root workspace resolves no third-party crate:

```sh
cargo test --manifest-path crates/anon-rpc/interop/Cargo.toml --locked
```

Its `http2` test runs 12 seeds of the simulated network from `poll-loop`, with an h2 0.4.21 server behind rustls on twenty-eight origins, and a 50 ms stream open. Each seed sends 85 calls under three isolation keys to seven origins, and draws a server class: small flow-control windows and stream limits; GOAWAY after three requests and refused streams; one HTTP/1.1-only origin and streams reset mid-body; or one origin that stops answering and one that sends a malformed frame. Six more origins get fixed patterns. A lone call's hello must not offer `h2`. Two calls that arrive together, one with a 5 MiB body, must share one connection that offers `h2`. A call that arrives while a lone call's server holds its answer must open one connection that offers `h2`. On an HTTP/1.1-only origin that closes each connection, two calls that arrive together offer `h2` once, and two that arrive later must not offer it again. On an origin whose server picks `h2` for two calls that arrive together, closes that connection, and then picks `http/1.1` only, a lone call a second later must offer `h2`, and a lone call after that must not. On an origin whose server picks `h2` for two calls that arrive together and closes, then closes each later connection after one call, a lone call a second later must use `h2`, and a lone call after that must not offer it. Every seed's transport takes a few kilobytes per write and then waits a millisecond, so requests leave in pieces. Every seed puts off three in ten of the loop's heavy steps to a later turn, and a separate test checks that some TLS handshake step waited for a turn and that none did with the `tls-handshake-skips-its-turn-share` canary on. One call in eight is dropped at a seeded moment, and the GOAWAY class closes the worker partway through. Ten more origins check sharing and reuse: a call with a streamed body, which can't be sent again, must not take an idle HTTP/1.1 connection that its server closed; a server that pads each DATA frame of a body nobody reads must not get more than 128 KiB of data in; calls on a connection whose writes fail while its server pings and sends data must fail within 65 seconds, and a later call must not take that connection; a call dropped during another call's 2 MiB upload must not reach the server long after it was dropped; four 2 MiB bodies left unread must not stop a later call on the same connection; two 300 kB bodies read after their server closed the connection must read whole; a dropped call that drives a connection must leave its partner's 2 MiB body whole; a call dropped while it waits for a stream must never reach the server; when a first handshake fails, at most one of its three calls may fail; and a server that drops its connection after processing one of two calls must not see that call again. Three origins send SETTINGS and then nothing. On one, two calls are cancelled at 20 s, after the PING, and a call arrives at 28 s; on the other, two calls are cancelled at 10 s, before any PING, and calls arrive at 22 s and 22.5 s. Each late call must answer within 2 s. The third allows two streams, which two calls hold until 25 s; a call that arrives at 5 s and waits for a stream must answer by 18 s. Every sixth seed also sends 64 calls under one key to 64 origins at once, and a pair under another key, and the other keys' calls must connect and share as they do without it. Half of all response bodies send their end one task turn after their piece channel closes. Two more origins serve gzip bodies from `http1::sim::gzip_peer`, and a 1 MiB body in stored blocks, to calls that leave the coding open, set their own `Accept-Encoding` or set a `Range`. On one, an answer is reset in the middle of its gzip member; the other closes its connection in the middle of one. Each of those calls must fail and never read a short body. The other gzip calls check the decoded bytes, the headers, and the errors for truncated, corrupt and bomb bodies, as the `encoded` seeds do on HTTP/1.1. Every seed fails when a server processes one request twice, on HTTP/1.1 or HTTP/2, when a short body reads as complete, when a call that reached a server fails with a `torKind` that invites a resend, or when a call outlives a worker shutdown by more than 500 ms. Each seed runs twice and must replay the same way. A separate test makes one call with a waker it counts, drops the call, and checks that no kept connection still holds that waker. The canary test turns on each `mux-*` canary and the four `gzip-*` canaries in `src/sim.rs` and checks that some seed catches it:

```sh
cargo test --manifest-path crates/anon-rpc/interop/Cargo.toml --locked --features sim --test http2
```

The client simulation, `cargo test -p anon-rpc --features test-route,sim --test sim`, runs the worker, replacing worker and pool over the simulated network. Its shared-client seeds start two to six workers, standalone or replacing, on one or two pairs of directories, at seeded times, with seeded calls and pauses under isolation keys, closes, drops, failed routes that force replacements, and corrupt state on a seeded pair. Some seeds add an outage of the Tor network, during which bootstraps wait and then fail and streams fail, some have the network call the version obsolete at a seeded time, some end a client's driver at a seeded time, and some panic in the client factory on a seeded start. Under the `sim` feature a client takes at most 3 workers, so seeds reach the bound. Workers that close during an outage close while their bootstrap waits. As in the native client, a recovery moves the state aside and keeps the client. A seed fails when two clients are live at once on one pair, when one isolation carries calls of two workers, which also catches a connection kept for one worker and taken by another, when the state of a pair moves aside twice, when a bootstrap finds its client closed under it, when a worker that its plan never closed sees `closed`, except a worker that held a client whose driver ended or whose start panicked, and a replacing one only on its first such call or while its pair is full, when a worker fails with `queue-full` with fewer than 3 workers on its pair, when a worker fails with `network-error` after an outage and the bounded recovery time that follows it, when a client starts after a worker learned that the version is obsolete, when a worker runs a call on the client of another pair, which some seeds invite by giving one pair the directory identity another pair's live client had, or when a client stays open after every worker closed. The canary test checks that each `registry-*`, `client-*` and `worker-shares-*` canary in `src/sim.rs`, `register-drops-past-the-bound` and `shelf-shares-across-workers`, fails some seed for its reason. A separate test checks that a committed seed shows a replacing worker answering after an outage. The replay test also runs, unarmed, the seeds that catch the driver-end, panic and bound canaries, and checks that committed seeds pass with a driver end, a factory panic and a call past the worker bound. The parked seeds make a direct worker that parks its actor and draw one to four callers at seeded times, with a close at a seeded time in half of them; a seed fails when a call hangs, fails without a close, or answers after the close it started behind. The `worker-never-spawns-its-parked-actor` canary leaves the actor parked. The pool handle seeds free tens of thousands of group handles at once, and fail when a cut call keeps its worker open past `idle_close` or when a later handle's close is lost; `pool-ends-a-call-on-a-full-queue` and `pool-binds-handles-in-a-table` bring back the two old faults. The `vectors` test, with the `tor` feature, checks through the process-wide table which spellings of a pair of directories share a client: `.`, `..` through missing directories and symlinks, doubled and trailing slashes, symlinked directories and relative paths, once with the directories missing and once with them made, so that the device and inode lookup gives the same answers.

The tests' TLS server and the benchmark's use committed certificate chains, in `interop/tests/certs/` and `bench/certs/`. Each holds a root, a leaf and the leaf's PKCS#8 key, made once with rcgen 0.14, and is valid from 1975 to 4096.

## Benchmarks

The `direct` benchmark in `bench/`, a workspace of its own with its own `Cargo.lock`, times a worker's fetches against a hyper 1 client. Both fetch from the same local server: a hyper server behind `tokio-rustls`, with TLS 1.3, HTTP/1.1 keep-alive and a committed test certificate. The worker dials the server through a test Tor seam that connects to `127.0.0.1` and trusts the server's root. Each client runs in a child process under `/usr/bin/time -l`, five times, interleaved with the other clients, and the median run is reported. CPU time, retired instructions and context switches per request subtract a run that only sets the client up.

- `anon-rpc` is the worker, with its callers on a `tokio` current-thread runtime that turns a `poll_loop::Driver` from an `AsyncFd`, so responses wake the runtime's thread and not the worker's network thread. `BENCH_DRIVER=0` runs the callers without the driver.
- `hyper` is the hyper-util legacy client with a `tokio-rustls` connector on a current-thread runtime, with TLS resumption off on the client and the server.
- `hyper-resume` is the same client with resumption on, against a server that sends tickets.
- `hyper-mt` is the `hyper` client on a multi-thread runtime.

In `small-seq`, `small-c8` and `small-c64`, 1, 8 and 64 callers at once send a 115-byte JSON-RPC request and read a 227-byte response. In `big-seq`, one caller reads 1 MiB bodies. In `cold`, the server closes each connection, so every request connects and shakes hands. To run every scenario, or one scenario for a comma-separated list of clients:

```sh
cd crates/anon-rpc/bench
cargo run --release --locked
cargo run --release --locked -- small-seq anon-rpc,hyper
```

The `burst` benchmark in the same workspace serves seven origins, each a hyper server that offers `h2` and `http/1.1`. In `one`, each of 200 rounds sends one call to a new isolation key, so every call shakes hands. In `burst`, each of 30 rounds sends 71 calls at once to the seven origins under a new key, in the first screen's counts per origin. It reports, per call, retired instructions above a run that only sets the client up and allocations; and per round, handshakes, the connections that chose `h2`, and the bytes each way on the servers' sockets. It compares the worker with `hyper-h1` (ALPN `http/1.1`), `hyper-alpn` (ALPN `h2` and `http/1.1`) and `hyper-h2only` (the legacy client with `http2_only`). Naming `anon-rpc-mt` runs the worker's callers on a 4-thread runtime; naming `anon-rpc-host` spawns each call on the worker's host loop, as the C ABI and Node do. Cells count each direction's bytes per connection in 498-byte Tor cells. In `warm` and `big`, every call reuses one key's connection; `big` reads a 1 MiB body; `idle` reports the heap each kept connection holds. `warm-burst` sends one call per origin, waits for the answers, then sends the 71-call burst under the same key, as an app does at a refresh; `warm-lone` runs only the first part, so the difference is the burst's cost. The worker alone runs two more. `late` sends one call per origin, waits until each has written its TLS hello, then sends the rest of the burst. `big-h2` reads 1 MiB bodies over an HTTP/2 connection that two calls opened. In `regroup`, each round under a new key sends two calls per origin, asks each server to close, sends one lone call per origin, then the 71-call burst. In `lone-again`, a first round under one key sends two calls together to one origin and asks its server to close, and each measured round sends one lone call there, which the server answers and then closes. `page` reads the JSON file that `BURST_PAGE` names under one key, and `page-h2`, for the worker alone, reads it over an HTTP/2 connection that two calls opened. The servers send its gzip copy, the same name with `.gz`, to a call that asks for gzip alone, and both lanes are skipped when `BURST_PAGE` is unset. A child that runs past 10 seconds is retried:

```sh
cd crates/anon-rpc/bench
cargo run --release --locked --bin burst
cargo run --release --locked --bin burst -- anon-rpc,hyper-h2only
```
