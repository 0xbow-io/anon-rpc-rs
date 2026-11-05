# anon-rpc

Tor-anonymized HTTP for Rust applications. `AnonRpcWorker` follows the JavaScript `AnonRpcWorker` of the [anon-rpc specification](https://github.com/0xbow-io/anon-rpc-rs/blob/main/SPEC.md): construct it, optionally await `ready`, call `fetch`, pull logs, and `close`. It runs in one of two modes: `AnonRpcWorker::tor` sends every request over an [Arti](https://gitlab.torproject.org/tpo/core/arti) Tor client running in your process, and `AnonRpcWorker::new` runs a hash-pinned worker bundle in an embedded sandbox.

## Install

The crate installs from the git tag of a release of this repository. The repository is private, so let Cargo fetch it with your git credentials:

```toml
# .cargo/config.toml
[net]
git-fetch-with-cli = true
```

Cargo ignores a dependency's `[patch]` section, so add this repository's patched `arti-client` and `saturating-time`, from the same tag, to the `[patch.crates-io]` section of your `Cargo.toml` file (see [Obsolete Tor software](#obsolete-tor-software) and [Windows](#windows)):

```toml
# Cargo.toml
[dependencies]
anon-rpc = { git = "https://github.com/0xbow-io/anon-rpc-rs", tag = "v0.4.0-beta.1" }

[patch.crates-io]
arti-client = { git = "https://github.com/0xbow-io/anon-rpc-rs", tag = "v0.4.0-beta.1" }
saturating-time = { git = "https://github.com/0xbow-io/anon-rpc-rs", tag = "v0.4.0-beta.1" }
```

## Quick start

```rust,no_run
# #[cfg(feature = "tor")]
use anon_rpc::{AnonRpcWorker, Body, TorConfig};
use http_body_util::BodyExt;

# #[cfg(feature = "tor")]
#[tokio::main]
async fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Starts bootstrapping Tor in the background and returns at once.
    let worker = AnonRpcWorker::tor(TorConfig::default());

    // Optional: fetch calls made before readiness wait for it.
    // worker.ready().await?;

    // A standard HTTP request, sent over Tor.
    let request = http::Request::post("https://rpc.example/")
        .header("content-type", "application/json")
        .body(Body::from(
            r#"{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}"#,
        ))?;
    let response = worker.fetch(request).await?;
    let body = response.into_body().collect().await?.to_bytes();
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

`fetch` returns when the response headers arrive, and the body streams. Dropping the `fetch` future or the response body cancels the transfer. `https` URLs are verified against the Mozilla roots in `webpki-roots` inside your process, so the Tor exit sees only ciphertext; `.onion` hosts work too.

Redirects follow the Fetch standard. Set `anon_rpc::Redirect::Manual` or `Redirect::Error` as a request extension to change the default, `Redirect::Follow`. Every response carries its final URL as an `anon_rpc::ResponseUrl` extension.

`AnonRpcWorker` is also a `tower_service::Service<http::Request<Body>>`, for clients that take a `tower` service.

Failures are `anon_rpc::Error` values whose `code()` is one of the specification's error codes, such as `network-error` or `closed`. Messages this crate writes never contain request or response content.

## alloy

With the `alloy` feature, `AnonRpcWorker::alloy_transport(url)` returns an alloy transport, so a provider's JSON-RPC traffic goes through the worker:

```rust,ignore
let client = alloy_rpc_client::RpcClient::new(worker.alloy_transport(url), false);
let provider = alloy_provider::ProviderBuilder::new().connect_client(client);
```

## Features

`tor`, on by default, provides `AnonRpcWorker::tor` and `TorConfig` and links Arti. With `default-features = false`, the crate leaves out the Tor client and keeps everything else, including the embedded worker host and `alloy`.

## Embedded workers

`AnonRpcWorker::new` starts a worker from its specifier contract, as the JavaScript `new AnonRpcWorker({ address, preExisting: { rpcProvider } })` does. It reads `workerHash()` and `workerResolvers()` through your `RpcProvider` and fetches the bundle from the first resolver (`https:`, `http:`, or `kps:`) that serves bytes with that hash. It runs only those bytes, in an embedded QuickJS sandbox that implements the specification's capability API: calls, KPS, storage, logs, config, readiness, and failure.

```rust,no_run
use std::sync::Arc;

use anon_rpc::{AnonRpcWorker, HttpRpcProvider, WorkerInit};

# async fn run() -> Result<(), anon_rpc::Error> {
let provider = Arc::new(HttpRpcProvider::new("https://ethereum-rpc.publicnode.com"));
let address = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27".parse()?;
let worker = AnonRpcWorker::new(WorkerInit::new(address, provider));
worker.ready().await?;
# Ok(())
# }
```

`AnonRpcWorker::from_bundle` runs bundle bytes you already hold, and takes their keccak256 hash as the worker's storage identity. Both serve the same `ready`, `fetch`, `accept_log`, `close`, `tower`, and alloy API as a Tor worker.

- `anon_rpc::specifier` exposes the specifier read, a single resolver's fetch, and the keccak256 hash as separate functions, for tools that publish or check a specifier.
- The specifier read and the bundle fetch are not anonymized. `HttpRpcProvider` posts to its URL over the plain network; implement `RpcProvider` to read the contract another way.
- `WorkerInit::config` reaches the worker as `anonRpcWorker.config`. `Value` holds any plain value (SPEC §9.4).
- Requests that the worker makes with `fetch` use the plain network and refuse loopback, private, and other non-global addresses unless `allow_private_networks` is set.
- `WorkerInit::expected_worker_hash` is the bundle hash the host requires. When it is set, the worker compares it with the specifier's `workerHash()` before fetching any bundle, and `ready` fails with `ProtocolError` when they differ.
- `WorkerInit::specifier_chain_id` is the chain the specifier contract is published on. When it is set, the worker asks `rpc_provider` for `eth_chainId` before the specifier read, and `ready` fails with `ErrorCode::ProtocolError` on any other chain. It does not limit the chains the worker's fetches reach.
- Storage is a SQLite database in `storage_dir`, one namespace per specifier address or bundle hash.
- A worker that throws, runs a guest entry for more than 5 seconds, or exhausts its 64 MiB heap or its stack fails alone; other workers keep serving.
- The sandbox provides no `WebAssembly`, so a worker that needs it does not run here. tor-js is one; for Tor, use `AnonRpcWorker::tor`, which runs Arti. The Nym and Nox workers are others (Nym also spawns a nested `Worker`), and their `ready` fails.
- A worker's log arguments, failure messages, and `Error::worker_code()` come from the worker. They are untrusted application data and can contain request content. `Error::details()` carries the failure's details (SPEC §8), plain values keyed by name, such as `torKind` from a Tor worker.

## Platform packages

The [Swift package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/swift), the [Kotlin package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/kotlin), and the [Flutter package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/flutter) bring `AnonRpcWorker` to iOS, macOS, and Android through this crate's C ABI, `anon-rpc-c-abi`. The [Node package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/node) binds the crate through a Node-API add-on. The [React Native package](https://github.com/0xbow-io/anon-rpc-rs/tree/main/packages/react-native) reaches the crate through the Swift and Kotlin packages.

## Isolation

One worker is one isolation group. A worker's requests reuse its HTTP connections and Tor circuits, so a server or exit can link them to each other. Two workers never share a circuit or a connection. Use a separate worker for each identity that must stay unlinkable, such as each wallet account.

A Tor worker also isolates by key inside one worker. The key is `anonOptions.isolationKey` (§9.3), a string of 1 to 256 bytes, in the request's `RequestFields` extension, which holds its forwarded entries (SPEC §9.1). Each key gets separate circuits, connections, and TLS session cache: requests with different keys, or with a key and without one, share none of them. The specification defines this option for every worker, and on the web the tor-js bundle that its specifier pins (0.4.4) also gives each key its own circuits and TLS session cache. A top-level `isolationKey`, where 0.4.0-alpha.6 read it, fails the request with `unsupported`. A key that is not a string of 1 to 256 bytes fails the request with `unsupported` here, and with tor-js's `INVALID_OPTIONS` code on the web, where the worker judges the key. Use one key per identity, such as an account or an operation with its receipt polls. Each distinct key builds its circuits, so a key per request adds a circuit build to every request. Calls without a key share circuits across hosts, so an exit can link a worker's unkeyed calls to different hosts.

`fetch` sets no deadline once the stream to the destination is open: a server that stops sending holds the call. A replacing worker's `call_timeout` (`callTimeoutMs` in the specification) bounds the whole call, its response body included; on a plain worker, put the call and the read under your own timeout, which drops their future.

Every call carries exactly one `user-agent` header, its value empty, after your other headers. It replaces any `user-agent` you set, so a call does not name the library or the platform.

On the web, tor-js reaches Tor through a KPS gateway. A gateway is blind to content only: it sees the client's IP address, its Tor guards, and its traffic timing, and it can refuse to reach a relay.

```rust,no_run
# #[cfg(feature = "tor")]
# async fn run(worker: anon_rpc::AnonRpcWorker, rpc: &str, account: &str) -> Result<(), anon_rpc::Error> {
use anon_rpc::{Body, RequestFields, Value};

let mut request = http::Request::post(rpc).body(Body::from("{}")).unwrap();
let options = Value::Map(vec![("isolationKey".into(), Value::String(account.into()))]);
request
    .extensions_mut()
    .insert(RequestFields(vec![("anonOptions".into(), options)]));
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
use anon_rpc::{AnonRpcWorker, ReplacingOptions, TorConfig, WorkerPool, WorkerPoolOptions};

# #[cfg(feature = "tor")]
#[tokio::main]
async fn main() -> Result<(), anon_rpc::Error> {
    let mut options = ReplacingOptions::default();
    options.call_timeout = Some(Duration::from_secs(90));
    let reads = AnonRpcWorker::replacing(|| AnonRpcWorker::tor(TorConfig::default()), options);

    let mut options = WorkerPoolOptions::new(4); // every worker alive, spares included
    options.spare = 1;
    options.idle_close = Some(Duration::from_secs(120));
    let pool = WorkerPool::new(|| AnonRpcWorker::tor(TorConfig::default()), options)?;
    let account = pool.group("account:0")?; // an AnonRpcWorker for this group
#   let _ = (reads, account);
    Ok(())
}
# #[cfg(not(feature = "tor"))]
# fn main() {}
```

Both return an ordinary `AnonRpcWorker`, so they serve `tower` and alloy clients as any worker does. Their `accept_log` fails with `unsupported`. When the budget is spent, a group that needs a worker waits, first come, first served. The least recently used group gives up its worker to it after that worker's calls and response bodies finish, or `call_timeout` after the group gave up its place. That group's later calls then wait for a place in turn. Which traffic shares a group is yours to decide.

They supervise each call as follows:

- **Call deadline.** `call_timeout` runs from the worker being ready to the end of the response body. A call with no response head by then fails with `timeout`, and counts against the route if it has no `isolationKey`; a body still open then fails with `timeout`, and the worker stays.
- **Exit failures.** No call is sent twice, and a call with an `isolationKey` replaces a worker only if the worker has failed. When one fails with `Error::is_tor_exit_failure`, you can resend it under a new random key, such as 16 random bytes in hex, which gets a new circuit. A followed redirect is several requests and an earlier one may have arrived, so for a call that is not safe to repeat, set `redirect` to `manual` or `error` on the first attempt and on every resend.
- **Hash refusal.** When a start fails because the specifier pins a bundle other than `expected_worker_hash`, no other worker starts. That call, every waiting call, and every later call and `ready` fail with the same error until `close`. In a pool, it also fails later `group` calls, later starts, and spare refills; a group whose worker is already running or starting keeps it. Other start failures still retire the worker and restart.

A failure whose `torKind` detail is `ClockSkew` means a clock disagreed with the Tor network's, which a new worker or key does not fix.

## Directories and runtime

`TorConfig` sets the directories Arti uses:

- `state_dir` holds persistent state, including the guards Tor chose. It defaults to `<platform local data dir>/anon-rpc/tor-state`, as Arti's does.
- `cache_dir` holds directory material that can be downloaded again. It defaults to `<platform cache dir>/anon-rpc/tor-cache`.

Where the platform has no such directory, such as Android, the default is the empty path, and starting a worker on it fails with `unsupported`; pass the directories there.

On Unix, Arti checks the permissions of both and refuses directories that other users can write to, which fails the worker with `permission-denied`. On Windows it checks only that each path is a directory.

Workers created with the same directories, once symlinks are resolved, share one Tor client, and with it one directory download and one set of guards. That client runs on the Tokio runtime that created the first of those workers, so keep that runtime alive while any of them is in use. `AnonRpcWorker::tor`, `AnonRpcWorker::new`, and `AnonRpcWorker::from_bundle` panic outside a Tokio runtime.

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

`accept_log` returns the worker's log entries one at a time: bootstrap progress, readiness, failure, and close, and the logs of an embedded worker. The worker keeps up to 1,000 undelivered entries and drops the oldest first. Until the first `accept_log` call, each entry is also emitted as a `tracing` event with target `anon_rpc`.

## Obsolete Tor software

When the Tor network starts requiring a protocol that the bundled Arti release lacks, every worker on the affected client fails with `unsupported` and a message asking you to update, and so does every Tor worker your process starts later, whatever its directories. Your process keeps running.

That guarantee comes from a patched arti-client that this repository builds against. Without the `[patch.crates-io]` entry that [Install](#install) shows, a dependent links unpatched upstream arti-client 0.47.0, which calls `std::process::exit(1)` in this situation ([tpo/core/arti#1932](https://gitlab.torproject.org/tpo/core/arti/-/issues/1932)).

## Windows

Windows counts `SystemTime` in 100 ns intervals, and saturating-time 0.5.0, which Arti uses to parse the Tor consensus, loops forever on a clock that coarse, so a Tor worker never becomes ready. This repository builds against a patched copy, which a dependent that runs on Windows needs through the `[patch.crates-io]` entry for `saturating-time` that [Install](#install) shows.

## iOS

With the `tor` feature, a build for iOS fails on libc 0.2.190 and later, which dropped iOS declarations that sysinfo 0.38 uses. Arti's memory quota requires sysinfo 0.38. Pin libc in your lockfile:

```sh
cargo update -p libc --precise 0.2.189
```
