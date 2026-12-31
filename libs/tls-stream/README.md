# tls-stream

The HTTPS client side of anon-rpc's direct path. It runs the TLS client from `libs/tls` over a `poll-loop` `ByteStream`, in place of `rustls`, `tokio-rustls` and `webpki-roots`. The crate depends only on libraries in this repository: `poll-loop`, `ecc-field`, `tls-client`, `tls-client-floor` and `x509-verify`.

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

- `TlsConfig::mozilla()` borrows the bundled Mozilla roots from a table built into the binary, so it parses nothing and copies no root. `TlsConfig::from_der_roots(bundle)` loads a bundle of DER certificates laid end to end, and `root_count` reports how many it holds. `TlsConfig::mozilla_and(bundle)` borrows the same table and copies only the bundle's roots, so a private root costs its own size and the Mozilla roots none. Build one `TlsConfig` and share it: every connection reads it and none changes it.
- `connect(config, server_name, stream, net)` runs the handshake over `stream` and returns a `TlsStream`. `server_name` is a DNS name or an IP literal. The handshake reads its entropy from `Net::fill_entropy` and the time it checks certificates against from `Net::unix_time_s`, so a run under `poll_loop::sim` is a function of its seed.
- `connect_known(config, server_name, stream, net, memo)` runs the same handshake with a `ChainMemo`, which the caller implements. When the server's Certificate arrives, the session asks the memo for a `KnownChain` by its `ChainDigest`, and skips the certificate path check if the memo returns one. The digest covers the memo's `partition`, the server name and the certificate octets, so a chain recorded in one partition never matches in another. A known chain holds only under the roots of the same `config`, and only while every certificate in the chain is valid at the seam's time. A chain whose path check passes goes to `record` at once, before the handshake ends, so the other handshakes of a burst find it. Recording it before the `CertificateVerify` message is safe: it vouches only that these octets pass the path check, and every handshake still checks the server's signature with the end entity's key. The check is `known::Chains` from `tls-client-floor`, which the browser worker shares; `tls-stream` re-exports its types. `connect` passes `NoMemo`, which remembers nothing. `PARTITION_BYTES_MAX` bounds a partition.
- `connect_negotiated(config, server_name, stream, net, memo)` runs the same handshake but offers ALPN `h2` before `http/1.1`, and returns `Negotiated::Http2` or `Negotiated::Http1` with the stream, so the caller's code for each protocol gets a stream of that protocol. A server that picks no protocol reads as `Http1`, because RFC 9113 section 3.2 runs HTTP/2 over TLS only through ALPN. `connect` and `connect_known` offer `http/1.1` alone.
- `TlsStream<S>` implements `ByteStream`. `poll_read` returns `Ok(0)` after the server's `close_notify`. `poll_write` takes at most `PLAINTEXT_CHUNK_BYTES` and returns the count it took. `poll_close` sends `close_notify`, then closes `S`. `handshake_ms` reports how long the handshake took on the seam's clock, and `protocol` reports the `Protocol` the server chose. `rest` passes to `S`, and the session closes if `S` can't rest. `keep_buffers(true)` asks the session to keep its record buffers while it waits, from the next read on. `keep_buffers(false)` returns to dropping them at once, even while a read waits. `poll_read_into` lends the caller's `Vec` to the session, which reads into it with no copy of its own and hands it back. `poll_read_into_at` does the same from an offset, and the octets before the offset come back as they were, so a caller can read after bytes it still holds. A caller that drops a lend and reads on with `poll_read` gets the new octets from the offset on. When keeping is turned off while a lend with nothing held waits, the session swaps the lent buffer for a `RELEASED_READ_BYTES` (512) buffer, which comes back in its place, so an idle connection keeps no large buffer.
- `TlsError` names what failed. `is_protocol_violation` is true when the server broke the protocol or sent a certificate the client refused.

## What the client offers

- TLS 1.3, with the suites `TLS_AES_128_GCM_SHA256`, `TLS_AES_256_GCM_SHA384` and `TLS_CHACHA20_POLY1305_SHA256`, and TLS 1.2 as a fallback through `Client::with_tls12` in `libs/tls`, with the ECDHE suites that `Client` offers there.
- The groups `X25519MLKEM768`, `SecP384r1MLKEM1024`, `X25519`, `secp256r1` and `secp384r1`, in that order, with key shares for `X25519MLKEM768` and `X25519`. The groups are `NamedGroup::DEFAULT` reordered so that each kind's group with a share comes first, plus `secp256r1`, which many TLS 1.2-only servers require. Some servers, `rustls` among them, take the first group in the client's list that they support. In the default order, such a server without ML-KEM takes `secp384r1` and answers with a `HelloRetryRequest`. That costs a round trip and a P-384 key.
- ALPN `http/1.1`, or `h2` and `http/1.1` in that order through `connect_negotiated`. Browsers offer the second list, so a server sees the same offer from this client as from a browser. The TLS client in `libs/tls` takes a server's choice only when it names a protocol the client offered.
- A full handshake on every connection. A connection keeps nothing for the next, so a server can't link two connections through a resumed session or a remembered group.

A server that speaks only TLS 1.2 gets the TLS 1.2 handshake. The ignored test `reaches_a_live_tls12_only_host` connects to the hosts in `libs/tls/fuzz/probe12-hosts.txt`.

## Roots

`crates/tls-stream/src/roots.der` is a byte-for-byte copy of the root store in the `privacy-pools-relayer-rs-v2` relayer. It holds the 112 roots of `webpki-root-certs` 1.0.12, the Mozilla set that `webpki-roots` 1.0.12 also carries. Its SHA-256 is `ed6d0b0927d58988bc98281bb8bce64497a2e06b1882396e5aba1e454099d95c`.

`cargo xtask generate` decodes each root of `roots.der` with `x509-verify` and writes `crates/tls-stream/src/prepared.rs`, the table that `mozilla()` borrows: where each root's subject sits in the bundle, and the name constraints Mozilla applies to it. `cargo xtask generate --check` fails when the table and the bundle differ. The test `the_prepared_table_is_a_fresh_parse_of_the_bundle` compares the table with `from_der_roots(roots.der)`, root by root and field by field. A root's certificate is decoded again when a chain names it as an issuer, as for a root loaded at run time.

`from_der_roots` splits a bundle with the DER reader of the `x509-verify` crate at load. It returns `TlsError::Roots` for an empty bundle, an element that isn't a `SEQUENCE`, a truncated element, a root `libs/tls` won't take, and more than `ROOTS_MAX` roots. `mozilla_and` refuses the same, counting the Mozilla roots toward `ROOTS_MAX`, and takes an empty bundle.

## How a connection runs

The `tls-client` `Client` borrows its crypto provider, and the provider holds the connection's `Net`. A `TlsStream` must own both, and a struct that owns a value and a borrow of it needs unsafe code. So the stream owns an async block instead. The block owns the provider, the `Client` that borrows it, and the transport `S`. Its state machine holds the borrow, and the compiler checks it.

The stream is a handle, and the block is its session. They trade messages through two bounded `std::sync::mpsc` channels: requests to read, write and close go one way, and answers go back. The handle polls the session inline from `poll_read`, `poll_write` and `poll_close` with the caller's waker, so a connection runs on its caller's thread and executor. Each request carries its buffer and each answer returns it, so no buffer is shared and nothing is locked. The session sends each answer with `try_send`, and the queues are sized so that a full queue is a bug, which a release assertion reports.

The split costs one copy each way. A write copies the caller's bytes before the session seals them, and the session hands the copy back, which the handle drops. A read copies the opened bytes into the caller's buffer. The read buffer is sized to the caller's read, up to 4 KiB, and dropped once the caller has taken its bytes. Once a read fills it, later reads can take up to `PLAINTEXT_CHUNK_BYTES`.

The session reads the transport into a 4 KiB buffer on the stack of the thread that polls it. After a read fills that buffer, it reads into a scratch buffer of `INCOMING_BYTES_MAX`, two whole records, until a read returns less than 4 KiB. The sessions on one thread run one at a time, so they share the stack's buffer, and a connection doesn't hold one. The session hands `tls-client` the bytes it read. `tls-client` assembles records in a buffer of its own and stops at the end of a record whose plaintext waits, so the session keeps the bytes past that point in a buffer sized to them. It hands those to `tls-client` before it reads the transport again, and drops the buffer once `tls-client` has taken them all.

Each time the session waits, it asks `tls-client` to drop its record, message and output buffers that are empty. `tls-client` sizes its record buffer to the record once the header is in, so a record that comes in pieces grows the buffer once. An idle connection holds no buffer for its records: a read that waits on an idle transport costs no heap. Each record after a drop costs two allocations, one for the header and one for the rest. An HTTP/2 server can split each frame across two records. A caller that streams such records can call `keep_buffers(true)` while it reads, so the session keeps the buffers between waits. Each read request carries the choice. When the caller turns keeping off while a read waits, the handle sends the session a release, so an idle connection drops its buffers at its next wait rather than after its next record.

## Bounds

| Bound | Constant | At the bound |
| --- | --- | --- |
| Roots in a bundle | `ROOTS_MAX` | `TlsError::Roots` |
| Bytes the server sends before the handshake ends | `HANDSHAKE_BYTES_MAX` | `TlsError::HandshakeBytes` |
| Plaintext bytes per write and per read | `PLAINTEXT_CHUNK_BYTES` | `poll_write` takes the first `PLAINTEXT_CHUNK_BYTES` |
| Bytes read from the transport at a time, and bytes a connection keeps from a read | `INCOMING_BYTES_MAX` | the next read waits until `tls-client` takes the kept bytes |
| Steps of the session per poll | `STEPS_PER_POLL_MAX` | the session wakes itself and yields |
| Octets of a memo's partition | `PARTITION_BYTES_MAX` | a release assertion: the caller picks the partition |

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
- `a-kept-remainder-loses-an-octet` drops the first of the bytes a read keeps past the end of a record.
- `a-memo-crosses-partitions` leaves the partition out of the chain digest, so a chain checked in one partition skips the check in the other.
- `h2-reads-as-http1` reports `Http1` for a server that chose `h2`.
- `http1-offers-h2` offers `h2` from `connect_known` as well.
- `release-waits-for-the-next-read` sends no release when keeping is turned off while a read waits, so the buffers stay until the next read.
- `a-failed-write-ends-reads` fails the reads with a write that fails after the handshake, so what the server sent before it closed is lost.
- `a-lent-read-overwrites-what-it-holds` fills a buffer lent through `poll_read_into_at` from its start, over the octets before the offset.
- `a-reclaimed-lend-reads-from-zero` reads a lend that its caller dropped from the buffer's start, not from the offset.
- `a-released-read-keeps-its-lent-buffer` keeps a large lent buffer when keeping is turned off while the read waits.
- `eof-reads-as-end` reads a transport that ends without `close_notify` as a clean end.

`interop/tests/sim.rs` runs a `rustls` `ServerConnection` as an in-memory server inside a `poll_loop::sim::World`. Echo clients send a seeded payload, start a read with buffers kept, turn keeping off, and close with `close_notify`. Cut clients have the server close the transport without `close_notify`, write once more, and expect `Io(UnexpectedEof)`. A wrong-name client expects `Certificate(HostnameMismatch)`. Each echo and cut client draws whether it connects through `connect_negotiated` or `connect_known`, and the seed picks whether the server offers `h2` and `http/1.1`, `http/1.1` alone, or no ALPN. The server cuts each flush at up to `CUTS_PER_FLUSH_MAX` seeded points, so headers and records split across writes, and a client's transport joins up to `COALESCED_READS_MAX` of those pieces into one read, so one read can end one record and start the next. A read through a lent buffer starts at a seeded offset of up to `HELD_BYTES_MAX` marked octets, and the read fails when any of them change. Half the time a lend at an offset that waits is dropped, and the client reads on with `poll_read`. Half the echo clients lend a 32 KiB buffer to the read that waits when keeping is turned off. The committed seeds run with no faults, with refused connections and resets, and with delays. A seed fails when any of these happen:

- An echo differs.
- A cut reads as a clean end.
- A client reads a protocol other than `h2` when it offered `h2` to a server that offers it, or other than `http/1.1` otherwise.
- A client closes without `close_notify`.
- A session told to release its buffers while a read waits still keeps them, or a lent buffer over 512 octets, at its next wait.
- A client never reports.
- A client fails with an error its faults don't explain.

A seed whose faults refused or reset every client is inconclusive. The set fails when a seed fails or when a kind of fault it asked for never fired.

## Checks

The tests run against `rustls` peers and oracles, so they sit in `interop/`, a workspace of its own with its own `Cargo.lock`. Run each command from `libs/tls-stream/interop`.

The peers' certificate chains are committed in `interop/tests/certs/`, one directory for each key type and name, and the benchmark's in `bench/certs/`. Each holds a root, a leaf and the leaf's PKCS#8 key, made once with rcgen 0.14, and is valid from 1975 to 4096.

- `cargo test --test runtime` runs a local `rustls` server on its own thread against the real `poll-loop` runtime. One test checks TLS 1.3, ALPN, the negotiated group and `close_notify`, and one checks that `connect_negotiated` reads `h2` from a TLS 1.3 and a TLS 1.2 server. One echoes several megabytes each way. The rest cover the server's `close_notify`, a transport cut without `close_notify`, a wrong name and an untrusted root. They also cover a TLS 1.2-only server, a TLS 1.2 server with `secp256r1` alone, an IP literal, a server that sends garbage, a handshake past its byte bound, a refused connection and a bad server name.
- `cargo test --test vectors` checks that the bundled roots are the 112 roots of `webpki-roots` 1.0.12 and that each malformed bundle is refused. It also checks each server name against the `rustls` parser.
- `cargo test --features sim --test sim` runs the committed seeds twice and compares the outcomes and digests, checks that each canary makes a seed fail, and checks that the comparator sees a changed run. The seeds' clients share one memo store across two partitions and connect at once, and each seed checks that each partition checks the chain once. One more check connects in turn through one memo: the known chain passes for its own name, roots and time, a wrong name, a changed chain, other roots and a time past its validity each run the check, and a server that presents the known chain with another key fails its signature.
- `SIM_FROM=<seed> SIM_COUNT=<count> cargo test --release --features sim --test sim hunt -- --ignored` runs fresh seeds.
- `cargo clippy --all-targets -- -D warnings`, with and without `--features sim`, here and in the root workspace with `-p tls-stream`.

## Benchmarks

`bench` is a separate workspace with its own lock file that pins `tokio`, `tokio-rustls` and `rustls` with `ring` as the incumbent. A local `rustls` server with a P-256 certificate echoes on threads of the parent process. `tls-stream` trusts its root through `mozilla_and`, as `tokio-rustls` adds it to the static `webpki-roots` anchors. `libs-tls-direct` and `libs-tls` copy every Mozilla root to the heap, as `from_der_roots` does. Each client runs in a child process under `/usr/bin/time -l`, five times, and the median run's CPU time, retired instructions and peak memory footprint are reported.

- `tls-stream` is this crate on a `poll-loop` runtime.
- `libs-tls-direct` drives the same `tls-client` configuration over the same `poll-loop` streams without the handle and session, so its gap to `tls-stream` is the cost of this crate.
- `libs-tls` and `libs-tls-x25519` drive `tls-client` over blocking sockets, with and without the ML-KEM share.
- `tokio-rustls` is the incumbent on a `tokio` current-thread runtime, with resumption off.

The scenarios are `handshake`, sequential connections that shake hands and close; `transfer-1mib`, sequential connections that each echo 1 MiB; and `hold-64`, which holds 64 connections open at once. `release` builds every crate at `opt-level = "z"`, the default of anon-rpc's release profile. `release-o3` builds every crate at `opt-level = 3`, the level anon-rpc's release profile sets for `tls-stream` and the crates it depends on. Run `cargo build --profile release-o3`, then `./target/release-o3/tls-stream-bench`, or name one scenario.
