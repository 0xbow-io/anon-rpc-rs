# anon-rpc

Tor-anonymized HTTP for Rust applications. `AnonRpcWorker` follows the JavaScript `AnonRpcWorker` of the [anon-rpc specification](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md): construct it, optionally await `ready`, call `fetch`, pull logs, and `close`. `AnonRpcWorker::tor` sends every request over an [Arti](https://gitlab.torproject.org/tpo/core/arti) Tor client running in your process.

## Install

The crate installs from the git tag of a release of this repository. Cargo ignores a dependency's `[patch]` section, so add this repository's patched `arti-client`, from the same tag, to the `[patch.crates-io]` section of your `Cargo.toml` file (see [Obsolete Tor software](#obsolete-tor-software)):

```toml
# Cargo.toml
[dependencies]
anon-rpc = { git = "https://github.com/0xbow-io/anon-rpc-rs", tag = "v0.4.0-beta.3" }

[patch.crates-io]
arti-client = { git = "https://github.com/0xbow-io/anon-rpc-rs", tag = "v0.4.0-beta.3" }
```

## Quick start

```rust,no_run
# #[cfg(feature = "tor")]
use anon_rpc::{AnonRpcWorker, Body, Request, TorConfig};

# #[cfg(feature = "tor")]
#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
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
# #[cfg(not(feature = "tor"))]
# fn main() {}
```

The quick start is also the `eth_block_number` example. To run it, replace `RPC_URL` with a JSON-RPC endpoint URL:

```sh
cargo run -p anon-rpc --example eth_block_number -- RPC_URL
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

`tor`, on by default, provides `AnonRpcWorker::tor` and `TorConfig` and links Arti. With `default-features = false`, the crate leaves out the Tor client and keeps everything else.

## Specifiers

This crate no longer runs worker bundles: the native worker-bundle host, its QuickJS sandbox, KPS over QUIC, and SQLite storage are gone, and `AnonRpcWorker::new` and `AnonRpcWorker::from_bundle` with them. The browser lanes still run bundles by address. The host can return if a network ships a bundle that needs no WebAssembly.

`anon_rpc::specifier` keeps the specifier read (`workerHash()` and `workerResolvers()`), the chain and hash checks, and the keccak256 hash, for tools that publish or check a specifier. The read is not anonymized: `HttpRpcProvider` posts to its URL over the plain network; implement `RpcProvider` to read the contract another way. A provider takes its parameters and returns its result as `provisional-json` values (`json::Value`). `HttpRpcProvider` writes the JSON-RPC request with sorted keys, as `serde_json` wrote it, and refuses a reply that repeats a key, which `serde_json` read as its last value.

`Error::details()` carries a failure's details (SPEC §8), plain values keyed by name, such as `torKind` from a Tor worker.

## Platform packages

The [Swift package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/swift), the [Kotlin package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/kotlin), and the [Flutter package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/flutter) bring `AnonRpcWorker` to iOS, macOS, and Android through this crate's C ABI, `anon-rpc-c-abi`. The [Node package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/node) binds the crate through a Node-API add-on. The [React Native package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/react-native) reaches the crate through the Swift and Kotlin packages.

## Isolation

One worker is one isolation group. A worker's requests reuse its HTTP connections and Tor circuits, so a server or exit can link them to each other. Two workers never share a circuit or a connection. Each thread that reads a response to its end keeps that connection for its next fetch through the same worker, so a caller on a multi-threaded executor can hold one idle connection per thread, up to 64 for each worker on each thread. A response body dropped before its end closes its connection. Use a separate worker for each identity that must stay unlinkable, such as each wallet account.

A Tor worker also isolates by key inside one worker. The key is `anonOptions.isolationKey` (§9.3), a string of 1 to 256 bytes, in the request's `RequestFields` extension, which holds its forwarded entries (SPEC §9.1). Each key gets separate circuits, connections, and TLS session cache: requests with different keys, or with a key and without one, share none of them. The specification defines this option for every worker, and on the web the tor-js bundle that its specifier pins (0.4.4) also gives each key its own circuits and TLS session cache. A top-level `isolationKey`, where 0.4.0-alpha.6 read it, fails the request with `unsupported`. A key that is not a string of 1 to 256 bytes fails the request with `unsupported` here, and with tor-js's `INVALID_OPTIONS` code on the web, where the worker judges the key. Use one key per identity, such as an account or an operation with its receipt polls. Each distinct key builds its circuits, so a key per request adds a circuit build to every request. Calls without a key share circuits across hosts, so an exit can link a worker's unkeyed calls to different hosts.

`fetch` sets no deadline once the stream to the destination is open: a server that stops sending holds the call. A replacing worker's `call_timeout` (`callTimeoutMs` in the specification) bounds the whole call, its response body included; on a plain worker, put the call and the read under your own timeout, which drops their future.

Every call carries exactly one `user-agent` header, its value empty, after your other headers. It replaces any `user-agent` you set, so a call does not name the library or the platform.

On the web, tor-js reaches Tor through a KPS gateway. A gateway is blind to content only: it sees the client's IP address, its Tor guards, and its traffic timing, and it can refuse to reach a relay.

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
#[tokio::main]
async fn main() -> Result<(), anon_rpc::Error> {
    let mut options = ReplacingOptions::default();
    options.call_timeout = Some(Duration::from_secs(90));
    let reads = AnonRpcWorker::replacing(|| AnonRpcWorker::tor(TorConfig::default()), options);

    let mut options = WorkerPoolOptions::new(4); // every worker alive, spares included
    options.spare = 1;
    options.idle_close = Some(Duration::from_secs(120));
    let roots = TlsRoots::mozilla()?; // read once, shared by every worker the pool starts
    let start = move || AnonRpcWorker::tor_with_roots(TorConfig::default(), &roots);
    let pool = WorkerPool::new(start, options)?;
    let account = pool.group("account:0")?; // an AnonRpcWorker for this group
#   let _ = (reads, account);
    Ok(())
}
# #[cfg(not(feature = "tor"))]
# fn main() {}
```

`AnonRpcWorker::tor` reads the Mozilla root certificates for each worker it starts. `TlsRoots::mozilla` reads them once, and `tor_with_roots` gives each worker a share of that copy.

Both return an ordinary `AnonRpcWorker`, so they serve `tower` and alloy clients as any worker does. Their `accept_log` fails with `unsupported`. When the budget is spent, a group that needs a worker waits, first come, first served. The least recently used group gives up its worker to it after that worker's calls and response bodies finish, or `call_timeout` after the group gave up its place. That group's later calls then wait for a place in turn. Which traffic shares a group is yours to decide.

They supervise each call as follows:

- **Call deadline.** `call_timeout` runs from the worker being ready to the end of the response body. A call with no response head by then fails with `timeout`, and counts against the route if it has no `isolationKey`; a body still open then fails with `timeout`, and the worker stays.
- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `Error::is_tor_exit_failure`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one may have arrived, so for a call that is not safe to repeat, set `redirect` to `manual` or `error` on the first attempt and on every resend.
- **Start failures.** A start that fails retires the worker, and the next call starts another.

A failure whose `torKind` detail is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Driving responses on your thread

A worker that runs its own network loop hands out a `poll_loop::Driver` for the calling thread with `AnonRpcWorker::driver`. Fetches polled on that thread then take their readiness from the driver's kernel queue, so a response wakes your thread directly instead of the worker's network thread first. Run the fetch with `Driver::block_on`, or register the driver's descriptor with your executor's reactor and call `Driver::turn` whenever it is readable. A thread holds one driver, and it has to keep turning it while fetches it polled are waiting. Replacing workers, pools and workers on a shared network return `unsupported`, as does a system without `kqueue` or `epoll`.

## Directories and runtime

`TorConfig` sets the directories Arti uses:

- `state_dir` holds persistent state, including the guards Tor chose. It defaults to `<platform local data dir>/anon-rpc/tor-state`, as Arti's does.
- `cache_dir` holds directory material that can be downloaded again. It defaults to `<platform cache dir>/anon-rpc/tor-cache`.

Where the platform has no such directory, such as Android, the default is the empty path, and starting a worker on it fails with `unsupported`; pass the directories there.

On Unix, Arti checks the permissions of both and refuses directories that other users can write to, which fails the worker with `permission-denied`. On Windows it checks only that each path is a directory.

Workers created with the same directories, once symlinks are resolved, share one Tor client, and with it one directory download and one set of guards. That client runs on the Tokio runtime that created the first of those workers, so keep that runtime alive while any of them is in use. `AnonRpcWorker::tor` panics outside a Tokio runtime.

When Arti cannot load the state in `state_dir`, the worker moves each state file, `state/<name>.json`, aside to `state/<name>.json.<n>` with the first unused `n` from 0, logs a warning that names it, and starts a new Tor client once. It moves files only while your process holds Arti's state lock (`state/state.lock`); otherwise, or when the new client fails too, the worker fails with `permission-denied`.

## Startup time

The first start downloads the Tor directory into `cache_dir`. The download usually takes a few seconds, and up to half a minute when a directory cache is slow. Later starts reuse the cached directory and are ready in under a second.

When Arti reports that the device's clock is skewed, `ready` fails with `network-error`, `torKind` `ClockSkew` in `Error::details()`, and Arti's description of the skew in the message. Tor cannot bootstrap until the clock is set correctly; start a new worker then.

Arti parses and verifies the directory in Rust, so an unoptimized build starts about 10 times slower. Optimize dependencies in your dev profile:

```toml
[profile.dev.package."*"]
opt-level = 1
```

## Logs

`accept_log` returns the worker's log entries one at a time: bootstrap progress, readiness, failure, and close. The worker keeps up to 1,000 undelivered entries and drops the oldest first. Until the first `accept_log` call, each entry is also emitted as a `tracing` event with target `anon_rpc`.

## Obsolete Tor software

When the Tor network starts requiring a protocol that the bundled Arti release lacks, every worker on the affected client fails with `unsupported` and a message asking you to update, and so does every Tor worker your process starts later, whatever its directories. Your process keeps running.

That guarantee comes from a patched arti-client that this repository builds against. Without the `[patch.crates-io]` entry that [Install](#install) shows, a dependent links unpatched upstream arti-client 0.49.0, which calls `std::process::exit(1)` in this situation ([tpo/core/arti#1932](https://gitlab.torproject.org/tpo/core/arti/-/issues/1932)).

## iOS

With the `tor` feature, a build for iOS fails on libc 0.2.190 and later, which dropped iOS declarations that sysinfo 0.38 uses. Arti's memory quota requires sysinfo 0.38. Pin libc in your lockfile:

```sh
cargo update -p libc --precise 0.2.189
```

## Benchmarks

The `direct` benchmark times a worker's fetches against a hyper 1 client. Both fetch from the same local server: a hyper server behind `tokio-rustls`, with TLS 1.3, HTTP/1.1 keep-alive and an rcgen certificate. The worker dials the server through a test Tor seam that connects to `127.0.0.1` and trusts the server's root. Each client runs in a child process under `/usr/bin/time -l`, five times, interleaved with the other clients, and the median run is reported. CPU time, retired instructions and context switches per request subtract a run that only sets the client up.

- `anon-rpc` is the worker, with its callers on a `tokio` current-thread runtime that turns a `poll_loop::Driver` from an `AsyncFd`, so responses wake the runtime's thread and not the worker's network thread. `BENCH_DRIVER=0` runs the callers without the driver.
- `hyper` is the hyper-util legacy client with a `tokio-rustls` connector on a current-thread runtime, with TLS resumption off on the client and the server.
- `hyper-resume` is the same client with resumption on, against a server that sends tickets.
- `hyper-mt` is the `hyper` client on a multi-thread runtime.

In `small-seq`, `small-c8` and `small-c64`, 1, 8 and 64 callers at once send a 115-byte JSON-RPC request and read a 227-byte response. In `big-seq`, one caller reads 1 MiB bodies. In `cold`, the server closes each connection, so every request connects and shakes hands. To run every scenario, or one scenario for a comma-separated list of clients:

```sh
cargo bench -p anon-rpc --no-default-features --features test-route --bench direct
cargo bench -p anon-rpc --no-default-features --features test-route --bench direct -- small-seq anon-rpc,hyper
```
