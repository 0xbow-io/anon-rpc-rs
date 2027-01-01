# websocket

websocket is a sans-I/O RFC 6455 WebSocket client codec. It writes the opening request, checks the server's 101 response, writes masked client frames and reads server frames. It owns no socket, clock or randomness: the caller moves the bytes, and gives the handshake nonce and each frame's mask key. The Nym gateway session runs over it on `ws` and `wss` in place of tokio-tungstenite.

The crate depends on three first-party crates for the handshake: `http1` reads the response head, `sha1-digest` and `ct-base64` derive `Sec-WebSocket-Accept`. Without the default `std` feature the crate is `no_std` with `alloc`, and holds the frame codec alone.

## Use

The handshake is read through typed states. `open` writes the request and returns an `Opening`, which only `read_response` consumes. A `Connection` exists only once a response has passed every check.

```rust
let target = websocket::Target { scheme: websocket::Scheme::Wss, host: "gateway.example", port: 9001, path: "/" };
let mut request = [0; websocket::REQUEST_BYTES_MAX];
let (mut opening, len) = websocket::open(&target, &nonce, &mut request)?;
/* write request[..len], read into `buffer` */
let (mut connection, head_len) = loop {
    match opening.read_response(&buffer)? {
        websocket::Upgrade::Partial(same) => { opening = same; /* read more into `buffer` */ }
        websocket::Upgrade::Open { connection, head_len } => break (connection, head_len),
    }
};
buffer.drain(..head_len);
```

`Connection::receive` reads from the start of its input and returns the bytes it consumed and at most one event: a text or binary message, a ping, a pong or a close. The caller drops the consumed bytes and calls again. A frame that arrives whole in one input comes back as a slice of that input. A frame or message that spans inputs is copied once, into the connection's message buffer.

```rust
let mut at = 0;
while at < input.len() {
    let received = connection.receive(&input[at..])?;
    at += received.consumed;
    match received.event {
        Some(websocket::Event::Binary(bytes)) => { /* a whole message */ }
        Some(websocket::Event::Close(_)) => { /* the server closes */ }
        _ => {}
    }
    if let Some(len) = connection.poll_transmit(mask(), &mut out)? { /* write out[..len] */ }
}
```

A ping leaves a pong owed, and a close leaves its echo owed; `poll_transmit` writes it, and `owes_control` says whether one is waiting. When pings arrive faster than the caller writes, only the latest is answered, as RFC 6455 section 5.5.3 allows and tungstenite does.

`send_binary_in_place` masks a payload the caller wrote at `buf[HEADER_BYTES_MAX..]` and writes the header just before it, so the frame is one contiguous range of the caller's buffer with no copy. `send_binary`, `send_text` and `ping` mask a payload into the caller's buffer, which needs `frame_len(payload.len())` bytes. `close` sends a close frame; once the server's close arrives, the connection is `Closed`. Every frame is sent unfragmented.

## Bounds

| Bound | Value | Error |
| --- | --- | --- |
| `FRAME_BYTES_MAX`, one frame's payload | 1,048,576 bytes | `ReceiveError::FrameTooLarge`, close code 1009 |
| `MESSAGE_BYTES_MAX`, a reassembled message | 1,048,576 bytes | `ReceiveError::MessageTooLarge`, close code 1009 |
| `MESSAGE_BYTES_FIRST`, the message buffer's first capacity, taken when a frame first spans inputs | 4,096 bytes | `ReceiveError::OutOfMemory` if the allocator refuses |
| `MESSAGE_BYTES_KEPT`, message buffer capacity kept between messages | 65,536 bytes | none: a larger buffer shrinks after its message |
| `CONTROL_BYTES_MAX`, a ping, pong or close payload | 125 bytes | `ReceiveError::ControlTooLarge`, `SendError::ControlTooLarge` |
| `CLOSE_REASON_BYTES_MAX`, a close reason | 123 bytes | `SendError::ControlTooLarge` |
| `HOST_BYTES_MAX`, the request's host | 255 bytes | `RequestError::Host` |
| `PATH_BYTES_MAX`, the request's path | 2,048 bytes | `RequestError::Path` |
| `REQUEST_BYTES_MAX`, the longest request `open` writes | 2,447 bytes | `RequestError::BufferTooSmall` for a shorter buffer |

The message buffer grows only by the bytes that arrive, never by a length the peer announces. A Nym gateway sends Sphinx packets of about 2.4 KiB and short JSON text, so 1 MiB leaves room; tungstenite's defaults are 16 MiB a frame and 64 MiB a message.

The reader refuses a masked server frame, set reserved bits, a reserved opcode, a fragmented or oversized control frame, a continuation with no message open, a new message inside a fragmented one, text that isn't UTF-8 (fragment by fragment, as tungstenite checks it), a one-byte close payload and any frame after the server's close. Each refusal leaves the connection `Failed`, and `ReceiveError::close_code` gives the code to close with. A close with a code RFC 6455 section 7.4 doesn't allow reads as a close with 1002 and is answered with 1002 "Protocol violation", as tungstenite answers it.

## Differences from tokio-tungstenite

The Nym gateway client (`common/client-libs/gateway-client`) opens its socket with tokio-tungstenite's `connect_async` on the gateway's listener URL, which runs tungstenite 0.30.0's client handshake.

The request is the same, byte for byte: `GET`, `Host` (lowercase, the port left out when it is the scheme's default), `Connection: Upgrade`, `Upgrade: websocket`, `Sec-WebSocket-Version: 13` and `Sec-WebSocket-Key`, in that order. Neither sends `User-Agent`, `Origin`, `Sec-WebSocket-Extensions` or `Sec-WebSocket-Protocol`. The fuzz target checks the bytes against tungstenite's `generate_request`. The differences are in which targets each writes and which responses each accepts:

| Input | tungstenite with `url` | websocket | Why |
| --- | --- | --- | --- |
| A host ending in a number that isn't a dotted-decimal IPv4 address, such as `1.2.3` or `0x7f.1` | `url` rewrites it to an address | refuses (`Host`) | the caller passes the listener's address as it is; no rewriting |
| A bracketed IPv6 host not in canonical form | `url` rewrites it | refuses (`Host`) | as above |
| A host with `%` | `url` decodes it | refuses (`Host`) | as above |
| A path byte outside RFC 3986's `pchar`, `/` and `?`, such as `^` or `{` | `http::Uri` writes some of them | refuses (`Path`) | RFC 3986 section 3.3 |
| `Connection: keep-alive, Upgrade` in the response | refuses: the first value must equal `Upgrade` | accepts | RFC 6455 section 4.1 asks for a token, and RFC 9110 section 7.6.1 makes `Connection` a token list |
| Two `Sec-WebSocket-Accept` fields | reads the first | refuses (`Accept`) | RFC 6455 section 11.3.3: the field appears at most once |
| A `Sec-WebSocket-Extensions` field in the response | ignores it | refuses (`Extension`) | RFC 6455 section 4.1: the client offered no extension |
| A response head with 101 to 124 fields, or over 65,536 bytes | reads it | refuses (`Head`) | http1's head bounds |

Both refuse a status other than 101, a version other than HTTP/1.1, an `Upgrade` other than `websocket`, a wrong accept value and a `Sec-WebSocket-Protocol` field. tungstenite compares the accept value with `==`; so does websocket, since the key and accept value cross the wire in the clear and aren't secret.

On frames, the fuzz target allows two differences. websocket refuses a bad frame header as soon as its bytes arrive, where tungstenite may first wait for more bytes and so reads a truncated input as the end of the stream. And websocket refuses any byte after the server's close, where tungstenite reports the connection closed. websocket sends no fragmented messages and no extensions.

## Assurance

- **Known-answer vectors.** `crates/websocket/tests/vectors.rs` holds RFC 6455's examples: the key and accept value of section 1.3, the frames of section 5.7 (unmasked and masked text, fragmented text, ping and pong, 256-byte and 64 KiB binary) read at every split, and the masked client frames. It also checks the request bytes for nine targets in tungstenite's format, the refused targets, the longest request, responses accepted at every cut and thirteen refused responses, the closing handshakes, nineteen refused frames, and the header codec's round trip over every opcode, reserved-bit and length class. Run them with `cargo test -p websocket-client --test vectors`.
- **Seeded simulation.** `crates/websocket/tests/sim.rs` runs the client against a model server for 400 seeds. Each seed handshakes (sometimes with a wrong accept value, a 200 status or an extension), then sends a script of text and binary messages, fragmented at random, with pings, pongs and a close, coalesced and split into random reads up to 3,000 bytes, and sometimes one of nine faults. The client sends frames by copy, in place and as text. The model server unmasks the client's frames and checks their lengths are minimal, that every ping got its pong and that the close was echoed. The digest of every seed's transcript is fixed in `SEEDS_DIGEST`. With the `sim` feature, eight canaries each break one rule in the codec, and the test checks that each fails a seed: mask-skips-last-byte (seed 3), split-header-skips-byte (30), continuation-drops-first-byte (3), ping-unanswered (4), close-not-echoed (6), masked-server-frame-accepted (10), text-unchecked (63), oversize-accepted (3). Run it with `cargo test -p websocket-client --features sim --test sim`, and fresh seeds with `SIM_FROM=<seed> SIM_COUNT=<count> cargo test -p websocket-client --features sim --release --test sim -- --ignored hunt`.
- **Differential fuzzing.** `fuzz/` is a cargo-fuzz workspace with its own lock file. The `differential` target feeds the same server bytes, split at random, to websocket and to tungstenite 0.30.0's `WebSocket` with websocket's bounds, and compares every message, the end (clean, refused, refused early) and the client's replies after unmasking. It compares websocket's binary, in-place and text frames with tungstenite's `Frame::format`, and the request `open` writes with tungstenite's for the same URL. The differences in the preceding sections are the only ones it allows, each counted by class. Run it from `fuzz/` with `cargo +nightly fuzz run --fuzz-dir . differential`. `cargo run --release --example replay -- <seed> <inputs>` replays the committed inputs and inputs built from the seed, twice, checks both runs give the same digest, and checks that each canary is caught.
- **Lean proof.** `crates/websocket/lean/` holds the frame header codec, `encode_header` and `decode_header`, as Charon and Aeneas extract it, and `Websocket/Proofs/Header.lean`. `wireLen` and `wireByte` state RFC 6455 section 5.2's header layout. `encode_header_spec`: for every header with a 4-bit opcode and 3 reserved bits, `encode_header` writes exactly `wireLen` bytes and each is `wireByte`, with the shortest length encoding. `decode_header_spec`: those bytes, with at least `wireLen` available, decode to the same header and length. `decode_partial`: with fewer available, they decode as `Partial`. `decode_encode` composes them: decoding inverts encoding. The axiom audit allows only Lean's three standard axioms. Run `./check.sh` in that directory once the workspace's `lean/lakefile.lean` requires the package; it also compares the extraction with the committed files.
- **No `unsafe`.** The crate has none, so it has no Kani proofs.

## Benchmark

`cargo run --release --no-default-features --example bench` in `fuzz/` times websocket beside tungstenite 0.30.0, the canaries compiled out, as the median of 15 interleaved rounds. `bench ours` and `bench theirs` run one side's workload alone, for `/usr/bin/time -l`. It sends 2,458-byte binary frames, the size of a Nym Sphinx packet, through tungstenite's `WebSocket::send` into a sink and through `send_binary_in_place` and `send_binary`, and receives streams of short binary frames and of 2,458-byte frames in 16 KiB reads through `WebSocket::read` and `Connection::receive`. A counting allocator gives each side's heap. tungstenite draws each mask key from `rand`'s thread generator, which its time includes; websocket's caller gives the key.

On an Apple M5 Max on 2026-12-31, load average 3.9 to 7.4 (other workers ran builds), the wall-time rows under `QUIET`:

| Row | tungstenite | websocket |
| --- | --- | --- |
| send a 2,458-byte binary frame | 68.5 ns | 30.5 ns in place, 31.0 ns into a buffer |
| receive a short binary frame (16 to 195 bytes) | 29.5 ns | 10.1 ns |
| receive a 2,458-byte binary frame | 137.8 ns | 13.9 ns |
| heap for a new connection and its first 2,000 short frames | 131,112 B in 2 allocations | 4,096 B in 1 allocation |
| heap per frame in the steady state | 0 | 0 |
| write calls per frame sent | 1 | 1 |
| state inline | 272 B | 352 B |
| whole workload alone: instructions | 619,692,446 | 256,893,009 |
| whole workload alone: peak footprint | 2,392,400 B | 2,130,256 B |

The bytes on the wire are the same on both sides, as RFC 6455 fixes them, and so is the number of reads for the same transport reads. websocket returns a frame that arrives whole as a slice of the caller's input; tungstenite copies each into its 128 KiB read buffer and then into the message.
