# http2

http2 is a sans-I/O HTTP/2 client codec, after RFC 9113 and RFC 7541. It writes requests and their bodies, reads responses and their bodies, and keeps the connection's flow control, settings, pings, resets and GOAWAY. It owns no socket, buffer or clock: the caller hands it the bytes it read and sends the bytes it wrote. `anon-rpc` drives it over a TLS stream that chose `h2`, so several calls to one origin share one connection.

The crate is `no_std` with `alloc` and has no dependencies.

## Use

`Connection::start` writes the client preface, the client's SETTINGS frame and a connection WINDOW_UPDATE into `out`, and returns the connection. No frame can be written before the preface, because no connection exists before it.

```rust
let mut out = Vec::new();
let mut connection = http2::Connection::start(&mut out);
let request = http2::Request { method: "POST", scheme: "https", authority: "rpc.example", path: "/", fields: &[("content-type", b"application/json")] };
let http2::Opened::Sending(body) = connection.open(&request, true, &mut out)? else { unreachable!() };
let sent = connection.send_body(body, payload, true, &mut out);
/* write `out` to the stream; read bytes into `input` */
let (next, used) = connection.read(&input, &mut out, &mut |event| match event {
    http2::Event::Head { stream, status, fields, end } => { /* the final response head */ }
    http2::Event::Data { stream, data, end } => { /* hand `data` on, then call `consumed` */ }
    _ => {}
})?;
connection = next;
input.drain(..used);
```

`open` checks the request, encodes its head with HPACK and writes a HEADERS frame and any CONTINUATION frames. Without a body it returns `Opened::Sent(stream)`, and the head ends the stream. With a body it returns `Opened::Sending(body)`, a `RequestBody` token, and only its holder can send DATA on that stream. `send_body` gives the token back as `BodySent::More` while the peer's window holds back part of the data. `send_capacity` says how many bytes the windows allow, and `Event::Writable` says when a WINDOW_UPDATE or a SETTINGS frame might have opened them. `BodySent::Gone` means the stream ended while its body was still going, so the rest has no reader.

`read` takes whole frames from its input and returns the bytes it used. It calls the closure once per event:

| Event | Meaning |
| --- | --- |
| `Head` | the final response head: its status, its other fields in order, and whether it ended the stream; interim 1xx heads are skipped |
| `Data` | body bytes, and whether they end the stream; trailers end the stream with an empty `Data` |
| `Reset` | the peer reset the stream; `unprocessed` is set for `REFUSED_STREAM` and for streams with IDs past a GOAWAY's last stream ID |
| `Failed` | the codec reset the stream for a `StreamError`, such as a malformed response |
| `Away` | the peer sent GOAWAY; no new stream can open |
| `Settings`, `Writable`, `Pong` | the peer's SETTINGS arrived, a window might have grown, a PING came back |

`Sent` records how far a request has gone: `Queued` with its start offset in the caller's output, `Consumed` once a streamed body has been taken, and `Written` once a byte past its start reached the transport. `body_taken` and `after_write(written)` move it on. `may_send_again(Loss::Connection)` is true only for `Queued`, and `may_send_again(Loss::Unprocessed)`, for `REFUSED_STREAM` or a stream past GOAWAY's last ID, is true unless the body was consumed, as RFC 9113 section 8.7 allows. The rule does no I/O, so every client of the codec can share it.

A connection error ends the connection: `read` consumes it, writes a GOAWAY with the code of the `Violation` into `out` and returns `Failed`. Every stream on it is gone. `go_away` ends it the same way with `NO_ERROR`.

The codec returns connection window as DATA arrives. The caller calls `consumed(stream, bytes)` for every DATA byte it was handed, after the bytes have left its hands, and the codec returns that stream's window from those calls. A stream's window starts at `STREAM_WINDOW_BYTES` and doubles, up to `STREAM_WINDOW_BYTES_MAX`, each time its reader has taken half of it. Padding goes back to the peer as it arrives and never counts towards a doubling, so only `consumed` grows a window. A reader that stops taking data stops its stream and no other. A stream that was never read holds at most `STREAM_WINDOW_BYTES` of unread data, and no stream holds more than `STREAM_WINDOW_BYTES_MAX`. `cancel` resets a stream with `CANCEL`. `flushed` tells the codec that the caller has sent what the codec wrote, which bounds the answers a peer can make it queue. `advance(now_ms)` passes in the caller's clock, which refills the idle-frame allowance.

## What it writes

Every connection writes the same opening, whoever the user is:

- SETTINGS with `ENABLE_PUSH` 0, `INITIAL_WINDOW_SIZE` 131,072 and `MAX_HEADER_LIST_SIZE` 65,536, in that order.
- WINDOW_UPDATE on stream 0 that raises the connection window to 4,194,304 bytes.

Request heads put the pseudo-header fields in the order `:method`, `:scheme`, `:authority`, `:path`, as hyper 1.13's client does, then the caller's fields in its order with names in lowercase. HPACK indexes a field when its entry takes at most half the peer's table, never indexes `authorization`, `proxy-authorization` or `cookie`, and doesn't index `content-length`. String literals use Huffman coding when it's shorter. The client never sends PRIORITY, never accepts server push and sends no padding.

Window goes back to the peer when half a window has arrived on the connection, or half a stream's window has been consumed. A stream's update adds the growth of its window to what was consumed. Unread bodies hold no connection window, so however many bodies the caller reads slowly, small answers on other streams keep flowing.

## What it reads

Responses are read as RFC 9113 section 8 asks of a client:

- A head's first field is `:status`, three digits from 100 to 999, and no other pseudo-header field appears. 101 is malformed.
- Field names are lowercase; values hold no NUL, CR or LF, and no space or tab at either end. `connection`, `keep-alive`, `proxy-connection`, `transfer-encoding` and `upgrade` are malformed, and so is `te` with any value but `trailers`.
- Every `content-length` value is the same decimal number, and the DATA bytes add up to it. A response to HEAD, and a 204 or 304 response, carries none.
- Trailers carry no pseudo-header field.

A malformed response resets its stream with `PROTOCOL_ERROR` and reports `Event::Failed`. The HPACK decoder keeps the dynamic table in step even then, because the table belongs to the connection.

## Bounds

Each bound is a named constant, and the error at the bound is typed.

| Bound | Value | At the bound |
| --- | --- | --- |
| `STREAM_WINDOW_BYTES`, the window each response stream starts with | 131,072 bytes | the peer waits for window |
| `STREAM_WINDOW_BYTES_MAX`, the largest window a stream grows to as it is read | 1,048,576 bytes | the window stops growing |
| `CONNECTION_WINDOW_BYTES`, the connection's receive window | 4,194,304 bytes | the peer waits for window |
| `HEADER_LIST_BYTES_MAX`, a decoded field list, 32 bytes per field included | 65,536 bytes | `StreamError::HeadersTooLarge` |
| `HEADER_BLOCK_BYTES_MAX`, an encoded header block over its frames | 65,536 bytes | `Violation::HeaderBlockTooLarge` |
| `CONTINUATIONS_MAX`, CONTINUATION frames in one block | 16 | `Violation::HeaderBlockTooLarge` |
| `DECODER_TABLE_BYTES`, the HPACK table the client lets the peer use | 4,096 bytes | `HpackError::TableSize` |
| `hpack::copied_bytes_max`, bytes one header block may copy: 2 × the list bound + 4 × the block + 2 × `DECODER_TABLE_BYTES` | 401,408 bytes for a 64 KiB block | `HpackError::Expansion` |
| `ENCODER_TABLE_BYTES_MAX`, the HPACK table the client keeps | 4,096 bytes | smaller tables only |
| `INTEGER_CONTINUATIONS_MAX`, continuation bytes of one HPACK integer | 4 | `HpackError::Integer` |
| `FRAME_BYTES_DEFAULT`, the largest frame the client accepts | 16,384 bytes | `Violation::FrameSize` |
| `STREAMS_MAX`, streams open at once | 100, or fewer if the peer says so | `OpenError::Busy` |
| `PEER_STREAMS_ASSUMED`, streams before the peer's SETTINGS arrive | 100 | `OpenError::Busy` |
| `INTERIM_HEADS_MAX`, 1xx heads before the final one | 16 | `StreamError::TooManyInterims` |
| `IDLE_FRAMES_MAX`, idle frames the allowance holds | 128 | `Violation::IdleFrames` |
| `IDLE_REFILL_MS`, the time that returns one idle frame to the allowance | 100 ms | |
| `PROGRESS_BYTES_MIN`, the least a WINDOW_UPDATE or late DATA frame spends of what it may return or send | 1,024 bytes | the frame counts as idle |
| `ANSWERS_UNSENT_MAX`, SETTINGS and PING answers since the last `flushed` | 32 | `Violation::AnswersUnsent` |
| `PINGS_UNANSWERED_MAX`, pings the client sent that have no answer | 4 | `ping` returns false |
| `REQUEST_FIELDS_MAX`, fields in one request: 100 headers and a `content-length` | 101 | `RequestError::TooManyFields` |
| `SPARE_FIELDS_BYTES_MAX`, the field buffer a connection keeps between header blocks | 1,024 bytes | a larger buffer is dropped; `spare_bytes` reports it |

A frame counts as progress only when it changes an open stream or the connection: a head, trailers, DATA with bytes, a reset of an open stream, the first SETTINGS, an acknowledgement or PING reply the client asked for, the first GOAWAY or one that refuses streams, a WINDOW_UPDATE while the client has sent DATA the server has not yet returned window for, and DATA on a stream the client reset, up to the window that stream left open. Each of these two spends at least `PROGRESS_BYTES_MIN`, so they make at most one progress frame per 1,024 bytes the client sent or left open. Every other frame is idle: empty DATA frames, PRIORITY frames, unknown frame types, other frames on closed streams, resets of closed streams, SETTINGS after the first, acknowledgements and PING replies nobody asked for, PINGs the client answers, any CONTINUATION before the last, a later GOAWAY that refuses nothing and a WINDOW_UPDATE with no DATA to credit. Each idle frame takes one from an allowance of `IDLE_FRAMES_MAX`. Progress fills the allowance, and each `IDLE_REFILL_MS` passed in through `advance` returns one. A server that pings once a second, or sends a SETTINGS now and then, is never refused, and a flood still is. A length in a frame header is checked against `FRAME_BYTES_DEFAULT` when its 3 bytes arrive. No allocation takes its size from a peer-sent length: header block fragments are copied from bytes in hand, up to `HEADER_BLOCK_BYTES_MAX`.

## Differences from h2

Each place where http2 refuses an input that the h2 0.4 crate's client accepts, or accepts one it refuses:

| Input | h2 0.4 | http2 | Why |
| --- | --- | --- | --- |
| A header block that decodes past the list bound | decodes up to 4 × its bound, then ends the connection | decodes the whole block to keep the table, keeps none of it, resets the stream | once the list is past its bound, only fields that enter the table are copied, so the work follows the block's bytes |
| More than 16 CONTINUATION frames, or a block over 65,536 bytes | at least 5 frames, more for a larger list bound; no block byte bound | `HeaderBlockTooLarge` | a byte bound caps memory whatever the frame count |
| An unfinished header block at the end of the input | decodes each fragment as it arrives, so an HPACK error can end the connection before END_HEADERS | decodes at END_HEADERS | one decode per block |
| A table size update at the start of a CONTINUATION fragment, after fields in the HEADERS fragment | reads it, because it decodes each fragment as a block of its own | `Compression(SizeUpdateAfterField)` | RFC 7541 section 4.2 allows a size update only at the start of a header block |
| A flood of empty DATA, PRIORITY or unknown frames | reads them | `IdleFrames` after 128 faster than one per 100 ms | the peer must move a response forward |
| A flood of PINGs or SETTINGS the client hasn't sent answers for | bounded by its send buffer | `AnswersUnsent` after 32 | a named bound |
| WINDOW_UPDATE with increment 0 on a stream | ends the connection | resets the stream, or ignores it on a closed stream | RFC 9113 section 6.9 makes it a stream error |
| An invalid field, such as one with an empty name, on a stream the server closed | ends the connection | ignores the header block after decoding it | RFC 9113 section 8.1.1 makes it a malformed message, which affects only its stream |
| Server push | refused when disabled | refused (`Push`) | the client advertises `ENABLE_PUSH` 0 |
| Field values with control bytes other than NUL, CR and LF | refused by `http::HeaderValue` | refused | same |

## Assurance

- **Known-answer vectors.** `crates/http2/tests/vectors.rs` decodes every example of RFC 7541 Appendix C, C.2 to C.6, and checks the dynamic table's entries and size after each block. It encodes C.4 and C.6 back to the same bytes, size update included. It checks the client preface and opening frames byte for byte. It reads a response in the first flight, padding, CONTINUATION, interim heads, trailers, malformed responses, content-length, REFUSED_STREAM, GOAWAY, pings and settings. It sends request bodies under the peer's window, fills the connection window over several streams, credits the connection once per byte after a cancel, and hits each connection error and each flood bound. It grows a stream's window from 128 KiB to 1 MiB as it is read, and moves open streams when the peer changes its initial window. It splits a large request head into CONTINUATION frames and resets a stream on a bad WINDOW_UPDATE. It bounds the bytes a block copies. It takes window returned 4 KiB at a time after a 600 KB upload, a PING each second for 300 seconds, and DATA in flight after a cancel, then refuses a flood after each. It returns padding on an unread stream without growing its window, and counts 1-byte WINDOW_UPDATE and late DATA frames as idle once they pass 1 KiB each. Run them with `cargo test -p http2`.
- **Differential fuzzing.** `fuzz/` is a cargo-fuzz workspace with the h2 0.4.21 crate's codec as the oracle. The `hpack` target decodes two header blocks through http2's decoder and through h2's `Codec`, compares the fields of each, and allows only the differences in the preceding table. It then round-trips generated fields through http2's encoder and decoder, and reads the encoder's blocks with h2. The `frames` target feeds generated server frames to a connection with four open streams, whole and in pieces at seed-chosen cuts. Both must give the same events, the same output and the same error. It reads the client's output with h2, and checks that h2 refuses what http2 refuses and that http2 refuses or resets what h2 refuses. The `hpack` target also checks every block's copied bytes against `copied_bytes_max`. The targets compare the frame layer only: they never call `consumed`, `cancel`, `send_body`, `ping` or `open` between reads, so flow control across client actions is checked by the vectors and by the anon-rpc seeds against h2's server. Run them from `fuzz/` with `cargo +nightly fuzz run --fuzz-dir . hpack` and `cargo +nightly fuzz run --fuzz-dir . frames`. `cargo run --release --example replay -- <seed> <inputs>` replays the committed inputs and inputs generated from the seed, twice, and checks that both runs give the same digest.
- The Huffman table is RFC 7541 Appendix B. A `const` check at compile time proves that its codes are canonical and fill the code space. Decoding refuses EOS, padding longer than 7 bits, and padding that isn't the high bits of EOS.
- The crate has no `unsafe`.
