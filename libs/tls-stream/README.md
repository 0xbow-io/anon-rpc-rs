# tls-stream

The HTTPS client side of anon-rpc's direct path. It runs the TLS client from `libs/tls` over a `poll-loop` `ByteStream`, in place of `rustls`, `tokio-rustls` and `webpki-roots`. The crate depends only on libraries in this repository: `poll-loop`, `sha2-hmac`, `tls-client`, `tls-client-floor` and `x509-verify`.

```rust,no_run
use std::future::poll_fn;
use std::sync::Arc;

use poll_loop::{ByteStream, Net, NetError};
use tls_stream::{TlsConfig, TlsError, connect};

async fn fetch(net: &Arc<dyn Net>, config: &Arc<TlsConfig>, host: &str) -> Result<Vec<u8>, TlsError> {
    let addresses = net.resolve(host, 443).await.map_err(TlsError::Net)?;
    let address = *addresses.first().ok_or(TlsError::Net(NetError::Resolve))?;
    let stream = net.connect(address).await.map_err(TlsError::Net)?;
    let mut tls = connect(config, host, stream, net).await?;
    let request = format!("GET / HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n");
    let mut sent = request.as_bytes();
    while !sent.is_empty() {
        let written = poll_fn(|cx| tls.poll_write(cx, sent)).await.map_err(TlsError::Net)?;
        sent = &sent[written..];
    }
    let mut response = Vec::new();
    let mut buffer = [0_u8; 8192];
    loop {
        let read = poll_fn(|cx| tls.poll_read(cx, &mut buffer)).await.map_err(TlsError::Net)?;
        if read == 0 {
            break;
        }
        response.extend_from_slice(&buffer[..read]);
    }
    poll_fn(|cx| tls.poll_close(cx)).await.map_err(TlsError::Net)?;
    Ok(response)
}

let config = TlsConfig::mozilla().expect("the bundled roots load");
```

## API

- `TlsConfig::mozilla()` loads the bundled Mozilla roots. `TlsConfig::from_der_roots(bundle)` loads a bundle of DER certificates laid end to end, and `root_count` reports how many it holds. Build one `TlsConfig` and share it: every connection reads it and none changes it.
- `connect(config, server_name, stream, net)` runs the handshake over `stream` and returns a `TlsStream`. `server_name` is a DNS name or an IP literal. The handshake reads its entropy from `Net::fill_entropy` and the time it checks certificates against from `Net::unix_time_s`, so a run under `poll_loop::sim` is a function of its seed.
- `connect_known(config, server_name, stream, net, known)` runs the same handshake, and skips the certificate path check where `known` names the chain the server presents. `known` is a `KnownChain` from `TlsStream::take_learned` after an earlier handshake under the same `config`. It holds only for the same server name and the same certificate octets, and only while every certificate in the chain is valid at the seam's time. The handshake still checks the server's signature over the handshake with the end entity's key. A handshake whose path check ran, and passed, gives its chain to `take_learned`.
- `TlsStream<S>` implements `ByteStream`. `poll_read` returns `Ok(0)` after the server's `close_notify`. `poll_write` takes at most `PLAINTEXT_CHUNK_BYTES` and returns the count it took. `poll_close` sends `close_notify`, then closes `S`. `handshake_ms` reports how long the handshake took on the seam's clock.
- `TlsError` names what failed. `is_protocol_violation` is true when the server broke the protocol or sent a certificate the client refused.

## What the client offers

- TLS 1.3, with the suites `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384` and `TLS_CHACHA20_POLY1305_SHA256`, and TLS 1.2 as a fallback through `Client::with_tls12` in `libs/tls`, with the ECDHE suites that `Client` offers there.
- The groups `X25519MLKEM768`, `SecP384r1MLKEM1024`, `X25519`, `secp256r1` and `secp384r1`, in that order, with key shares for `X25519MLKEM768` and `X25519`. The groups are `NamedGroup::DEFAULT` reordered so that each kind's group with a share comes first, plus `secp256r1`, which many TLS 1.2-only servers require. Some servers, `rustls` among them, take the first group in the client's list that they support. In the default order, such a server without ML-KEM takes `secp384r1` and answers with a `HelloRetryRequest`. That costs a round trip and a P-384 key.
- ALPN `http/1.1`.
- A full handshake on every connection. A connection keeps nothing for the next, so a server can't link two connections through a resumed session or a remembered group.

A server that speaks only TLS 1.2 gets the TLS 1.2 handshake. The ignored test `reaches_a_live_tls12_only_host` connects to the hosts in `libs/tls/fuzz/probe12-hosts.txt`.

## Roots

`crates/tls-stream/src/roots.der` is a byte-for-byte copy of the root store in the `privacy-pools-relayer-rs-v2` relayer. It holds the 112 roots of `webpki-root-certs` 1.0.12, the Mozilla set that `webpki-roots` 1.0.12 also carries. Its SHA-256 is `ed6d0b0927d58988bc98281bb8bce64497a2e06b1882396e5aba1e454099d95c`.

`TlsConfig` splits a bundle with the DER reader of the `x509-verify` crate at load. It returns `TlsError::Roots` for an empty bundle, an element that isn't a `SEQUENCE`, a truncated element, a root `libs/tls` won't take, and more than `ROOTS_MAX` roots.

## How a connection runs

The `tls-client` `Client` borrows its crypto provider, and the provider holds the connection's `Net`. A `TlsStream` must own both, and a struct that owns a value and a borrow of it needs unsafe code. So the stream owns an async block instead. The block owns the provider, the `Client` that borrows it, and the transport `S`. Its state machine holds the borrow, and the compiler checks it.

The stream is a handle, and the block is its session. They trade messages through two bounded `std::sync::mpsc` channels: requests to read, write and close go one way, and answers go back. The handle polls the session inline from `poll_read`, `poll_write` and `poll_close` with the caller's waker, so a connection runs on its caller's thread and executor. Each request carries its buffer and each answer returns it, so no buffer is shared and nothing is locked. The session sends each answer with `try_send`, and the queues are sized so that a full queue is a bug, which a release assertion reports.

The split costs one copy each way. A write copies the caller's bytes before the session seals them. A read copies the opened bytes into the caller's buffer. The read buffer is sized to the caller's read, up to 4 KiB, and kept for the next read. Once a read fills it, later reads can take up to `PLAINTEXT_CHUNK_BYTES`, so an idle connection holds a small buffer.

The session reads the transport into a staging buffer of `INCOMING_BYTES`, the size `rustls` reads at a time. `tls-client` assembles records in a buffer of its own, so a larger staging buffer saves only system calls. Those calls show in a large transfer, so a read that fills the whole buffer widens it to `INCOMING_BYTES_MAX`, two whole records, for the connection's later reads. The session hands `tls-client` the staged bytes from an offset and moves none of them, and it reads the transport again only once `tls-client` has taken them all.

## Bounds

| Bound | Constant | At the bound |
| --- | --- | --- |
| Roots in a bundle | `ROOTS_MAX` | `TlsError::Roots` |
| Bytes the server sends before the handshake ends | `HANDSHAKE_BYTES_MAX` | `TlsError::HandshakeBytes` |
| Plaintext bytes per write and per read | `PLAINTEXT_CHUNK_BYTES` | `poll_write` takes the first `PLAINTEXT_CHUNK_BYTES` |
| Bytes read from the transport at a time | `INCOMING_BYTES`, then `INCOMING_BYTES_MAX` once a read fills the buffer | the next read waits until `tls-client` takes these |
| Steps of the session per poll | `STEPS_PER_POLL_MAX` | the session wakes itself and yields |

Nothing is allocated from a length the server sent. `tls-client` and `x509-verify` bound the records, messages and certificates they parse.

## Errors

| `TlsError` | Cause | As a `NetError` |
| --- | --- | --- |
| `Roots` | `from_der_roots` refused the bundle | `Io(InvalidInput)` |
| `ServerName` | the name is neither a DNS name nor an IP literal | `Io(InvalidInput)` |
| `Entropy` | `Net::fill_entropy` failed | `Io(Other)` |
| `Certificate(error)` | the certificate chain or the name check failed | `Io(InvalidData)` |
| `Protocol(error)` | the server broke TLS, or sent an alert | `Io(InvalidData)` |
| `HandshakeBytes` | the handshake passed `HANDSHAKE_BYTES_MAX` | `Io(InvalidData)` |
| `Net(error)` | the transport failed | `error` |

`connect` returns the `TlsError`. After the handshake, `ByteStream` methods return the `NetError` of the same row. A transport that ends without `close_notify` is `Io(UnexpectedEof)`, and a write after `poll_close` is `Io(BrokenPipe)`.

For anon-rpc's error codes, `Certificate`, `Protocol` and `HandshakeBytes` are protocol errors, `Net` is a network error, and `ServerName` is an unsupported request. After the handshake, `Io(InvalidData)` from a `TlsStream` is a protocol error.

## Simulation

With the `sim` feature, `sim::arm(config, Some(name))` returns a copy of a config with one canary armed, a defect planted on purpose, and `sim::CANARIES` lists them:

- `read-drops-a-byte` hands the caller one byte fewer than a record carried.
- `close-skips-close-notify` closes the transport without sending `close_notify`.
- `an-empty-read-answers-as-end` reads a read that would wait before any plaintext arrives as a clean end.
- `eof-reads-as-end` reads a transport that ends without `close_notify` as a clean end.

`interop/tests/sim.rs` runs a `rustls` `ServerConnection` as an in-memory server inside a `poll_loop::sim::World`. Echo clients send a seeded payload and close with `close_notify`. Cut clients have the server close the transport without `close_notify` and expect `Io(UnexpectedEof)`. A wrong-name client expects `Certificate(HostnameMismatch)`. The committed seeds run with no faults, with refused connections and resets, and with delays. A seed fails when any of these happen:

- An echo differs.
- A cut reads as a clean end.
- A client closes without `close_notify`.
- A client never reports.
- A client fails with an error its faults don't explain.

A seed whose faults refused or reset every client is inconclusive. The set fails when a seed fails or when a kind of fault it asked for never fired.

## Checks

The tests run against `rustls` peers and oracles, so they sit in `interop/`, a workspace of its own with its own `Cargo.lock`. Run each command from `libs/tls-stream/interop`.

The peers' certificate chains are committed in `interop/tests/certs/`, one directory for each key type and name, and the benchmark's in `bench/certs/`. Each holds a root, a leaf and the leaf's PKCS#8 key, made once with rcgen 0.14, and is valid from 1975 to 4096.

- `cargo test --test runtime` runs a local `rustls` server on its own thread against the real `poll-loop` runtime. One test checks TLS 1.3, ALPN, the negotiated group and `close_notify`. One echoes several megabytes each way. The rest cover the server's `close_notify`, a transport cut without `close_notify`, a wrong name and an untrusted root. They also cover a TLS 1.2-only server, a TLS 1.2 server with `secp256r1` alone, an IP literal, a server that sends garbage, a handshake past its byte bound, a refused connection and a bad server name.
- `cargo test --test vectors` checks that the bundled roots are the 112 roots of `webpki-roots` 1.0.12 and that each malformed bundle is refused. It also checks each server name against the `rustls` parser.
- `cargo test --features sim --test sim` runs the committed seeds twice and compares the outcomes and digests, checks that each canary makes a seed fail, and checks that the comparator sees a changed run. One more check connects once, then with the chain it learned: the chain passes for its own name, roots and time, and fails a wrong name and a time past its validity.
- `SIM_FROM=<seed> SIM_COUNT=<count> cargo test --release --features sim --test sim hunt -- --ignored` runs fresh seeds.
- `cargo clippy --all-targets -- -D warnings`, with and without `--features sim`, here and in the root workspace with `-p tls-stream`.

## Benchmarks

`bench` is a separate workspace with its own lock file that pins `tokio`, `tokio-rustls` and `rustls` with `ring` as the incumbent. A local `rustls` server with a P-256 certificate echoes on threads of the parent process. Each client runs in a child process under `/usr/bin/time -l`, five times, and the median run's CPU time, retired instructions and peak memory footprint are reported.

- `tls-stream` is this crate on a `poll-loop` runtime.
- `libs-tls-direct` drives the same `tls-client` configuration over the same `poll-loop` streams without the handle and session, so its gap to `tls-stream` is the cost of this crate.
- `libs-tls` and `libs-tls-x25519` drive `tls-client` over blocking sockets, with and without the ML-KEM share.
- `tokio-rustls` is the incumbent on a `tokio` current-thread runtime, with resumption off.

The scenarios are `handshake`, sequential connections that shake hands and close; `transfer-1mib`, sequential connections that each echo 1 MiB; and `hold-64`, which holds 64 connections open at once. `release` builds with the anon-rpc release profile, `opt-level = "z"`. `release-o3` builds at `opt-level = 3`. Run `cargo build --profile release-o3`, then `./target/release-o3/tls-stream-bench`, or name one scenario.
