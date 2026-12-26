# http1

http1 is a sans-I/O HTTP/1.1 client codec. It reads response heads, decides how each response body ends, decodes chunked bodies, and writes request heads and chunked request bodies. It owns no connection, buffer or clock: the caller reads and writes the bytes and hands them in. `anon-rpc` drives it over its own non-blocking streams in place of hyper, so it reads responses the way hyper 1.13's client does, with httparse 1.10.1 as its head parser.

The crate has two dependencies: `ct-hex`, which reads the hex digits of a chunk size, and `inflate-decoder`, which decodes a gzip body.

## Use

A response is read through typed states. `AwaitingHead` reads a head; once the final head is in, it gives way to a `BodyReader`, or to the body's end when the response has none. A body can't be read before its head, and no byte is read past a body's end.

```rust
let mut reader = http1::AwaitingHead::for_method("POST");
let (head, mut body) = loop {
    match reader.read(&buffer)? {
        http1::HeadRead::More(same) => { reader = same; /* read more bytes into `buffer` */ }
        http1::HeadRead::Interim { next, used_bytes } => { reader = next; buffer.drain(..used_bytes); }
        http1::HeadRead::Final { head, body, used_bytes } => { buffer.drain(..used_bytes); break (head, body); }
    }
};
let end = loop {
    match body {
        http1::Body::Done(end) => break end,
        http1::Body::More(rest) => {
            let (next, used) = rest.read(&buffer, &mut data)?;
            buffer.drain(..used);
            body = next;
            /* when `next` is `More`, read more bytes into `buffer`; at the close, call `close` */
        }
    }
};
```

`HeadRead::More` means more bytes can complete the head. An interim response, a 1xx status other than 101, is a whole head with no body: hyper skips it, and so does the reader, which hands back the reader for the final response and the bytes to drop. The caller bounds how many interim responses it skips.

`BodyReader::read` appends the body's data to the caller's `Vec`, takes every byte of its input while the body goes on, and none past the body's last byte: those belong to the next response. When the server closes the connection, `BodyReader::close` ends a body that runs until the close, and returns `BodyError::Truncated` for a body with a length or chunks still to come. `BodyEnd::keep_alive` says whether the connection can carry another request. The caller owns the data buffer and bounds its size.

The reader is built from three functions that are public too. `parse_head` returns `None` while more bytes can complete the head. `framing` gives the body's framing, `Empty`, `Length(n)`, `Chunked` or `UntilClose`, and whether the connection stays open after the body. `ChunkedDecoder::decode` reads a chunked body in pieces of any size.

`write_request_head` writes `METHOD target HTTP/1.1`, each header line as `Name: value`, and the empty line. It checks every input before it writes, so on an error the output is as it was. `write_chunk` and `write_last_chunk` write a chunked request body: a chunk-size line in uppercase hex, the data and CRLF, and `0\r\n\r\n` at the end. An empty `write_chunk` writes nothing, because an empty chunk ends the body. `SET_BY_CLIENT` lists the request fields a client writes itself or that RFC 9110 section 7.6.1 and RFC 9112 section 9.6 make hop-by-hop: `Host`, `Connection`, `Content-Length`, `Transfer-Encoding`, `Keep-Alive`, `TE`, `Trailer`, `Upgrade`, `Proxy-Connection` and `Expect`. `set_by_client` matches a name against it without regard to case. `anon-rpc` and the browser worker both drop the caller's fields that it matches.

## What it reads

### Response heads

`parse_head` reads what httparse's `Response::parse` reads under hyper's default configuration, with 100 header slots:

- Empty lines (CRLF or a bare LF) before the status line are skipped.
- The status line is `HTTP/1.0` or `HTTP/1.1`, one space, three digits, then either a line end or one space and a reason phrase of tabs, spaces, visible ASCII and bytes from 0x80. The reason phrase isn't kept.
- Each header line is a name of token bytes, a colon, optional spaces and tabs, a value of tabs, spaces, visible ASCII and bytes from 0x80, and a line end. A space before the colon, a line folded onto the next (obs-fold) and a control byte in the value are errors.
- Line ends are CRLF or a bare LF. A CR followed by any other byte is an error.
- The head ends at the first empty line, which `used` includes.

`ResponseHead` holds the minor version, the status and one copy of the head's bytes. `headers()` gives each header line in order: its name in lowercase, as hyper's `HeaderName` stores it, and its value's bytes without the spaces and tabs around them. `values(name)` gives the values of the lines with one name. Values keep bytes from 0x80, as hyper keeps them. A head costs two allocations, the copy and a list of 16-byte offsets per line, so it never allocates per header line.

### Body framing

`framing` follows hyper's `Client::decoder` and RFC 9112 section 6.3:

1. Status 101 has no body and ends the connection's HTTP use: `(Empty, false)`.
2. Other 1xx statuses, 204 and 304 have no body.
3. A response to a HEAD request has no body.
4. With a `Transfer-Encoding` header, the body is chunked when the last value's last comma-separated item is `chunked` in any case, and runs until the close otherwise. `Content-Length` is then ignored. An HTTP/1.0 response with `Transfer-Encoding` is an error.
5. Otherwise every `Content-Length` value, split at commas, must be the same decimal number, at most `u64::MAX - 2`; a value with a byte outside tab and visible ASCII, an empty item, a sign or a different number is an error.
6. With neither header, the body runs until the close.

The connection stays open for HTTP/1.1 and closes for HTTP/1.0, unless a `Connection` header lists `close` (which no later header undoes) or, for HTTP/1.0, `keep-alive`. A body that runs until the close always closes it.

### Chunked bodies

`ChunkedDecoder` reads RFC 9112 section 7.1 chunked coding, and refuses every body outside its grammar:

- A chunk-size line is 1 to 16 hex digits of either case, then `chunk-ext`, then CRLF. `chunk-ext` is `*( BWS ";" BWS ext-name [ BWS "=" BWS ext-val ] )` (section 7.1.1): a name is a token, and a value is a token or a quoted-string (RFC 9110 sections 5.6.2 and 5.6.4). Extensions are checked and then ignored, as section 7.1.1 lets a recipient do. Unlike that grammar, spaces and tabs may also come before the CR, after the size or after a whole extension name or value, as in `5 \r\n` or `5;a=b\t\r\n`. hyper 1.13 reads them, some servers send them, and a size line with them can be read only one way. An extension without a name, or an `=` without a value, is still refused.
- Chunk data is followed by CRLF.
- After the size-0 chunk, the trailer section is field lines, `field-name ":" field-value CRLF`, then CRLF. A name is a token, and a value holds tabs, spaces, visible ASCII and bytes from 0x80 (RFC 9110 section 5.5). Its fields are ignored.
- Every line ends in CRLF. A bare LF or a CR followed by any other byte is an error: RFC 9112 section 2.2 lets a recipient refuse a bare LF, and hyper 1.13 refuses it in a chunked body.

### Gzip bodies

A client that sets neither `Accept-Encoding` nor `Range` can ask for gzip and decode it for its caller, as a browser's network layer and Android's client do. `offers_gzip` takes a request's header names and says whether the request leaves the coding to the client; the client then sends `ACCEPT_ENCODING: GZIP`. `is_gzip` takes a response's `Content-Encoding` values and says whether they name gzip alone: one value, `gzip` or `x-gzip` in any case, with spaces and tabs around it ignored. A response with any other coding, or a list of codings, keeps its bytes.

`Gunzip` decodes the body's data, the bytes after any chunked framing, as they arrive:

- `decode` takes what it can of its input, advancing the slice, and appends at most `DECODED_STEP_BYTES_MAX` decoded bytes to the caller's vector in at most `DECODE_PASSES_MAX` decoder passes. The caller calls it again while input is left, and each call takes input or writes output.
- One member ends where its trailer ends, and the next byte starts another member, so a multi-member body decodes as one. Bytes after a member that aren't a gzip header are `CodingError::Corrupt`.
- `finish`, at the body's end, returns `CodingError::Truncated` when the body ends inside a member. A body with no bytes decodes to no bytes.
- A fault in a member, such as a bad check value, is `CodingError::Corrupt` with the decoder's error, and every later call returns the same error.
- The decoder holds the last 32 KiB of the member and at most 16 KiB more, one pass of output, so 48 KiB whatever the length of the body. It grows its window to 48 KiB in one allocation once a body needs more than 16 KiB, and the caller's vector to the rest of the step in one, so no reallocation holds two copies past that. It copies each decoded byte out once.
- Decoded bytes past `DECODED_BYTES_FREE`, or past `decoded_per_wire_max` times the encoded bytes taken, whichever is larger, are `CodingError::TooLarge`. The caller passes `DECODED_PER_WIRE_MAX`. deflate can expand a byte about 1,032 times, so a small body can't make the caller hold more than that bound.

The `sim` feature adds `sim::gzip_peer`, which writes a gzip body for a simulator from a shape and a seed: one member or several, with the optional header fields and a cut inside each header field, fixed-code blocks whose matches reach back up to 32 KiB, and truncated, corrupt or bomb bodies. `sim::stored_gzip` wraps a payload in one member of stored blocks, so a large body costs no compression. The seeds of `anon-rpc`, its HTTP/2 seeds and the browser worker's seeds serve them as an encoded peer.

## Bounds

| Bound | Value | Error |
| --- | --- | --- |
| `HEAD_BYTES_MAX`, a response head with its empty line | 65,536 bytes | `HeadError::TooLarge` |
| `HEADERS_MAX`, header lines in a response head | 100 | `HeadError::TooLarge` |
| `CONTENT_LENGTH_MAX` | `u64::MAX - 2` | `HeadError::TooLarge` |
| `CHUNK_LINE_BYTES_MAX`, one chunk-size line with its CRLF | 4,096 bytes | `ChunkedError` |
| `EXTENSION_BYTES_MAX`, chunk extensions in a body, counted after each line's first `;` without CRs | 16,383 bytes | `ChunkedError` |
| `TRAILER_BYTES_MAX`, the trailer section | 16,383 bytes | `ChunkedError` |
| `TRAILER_FIELDS_MAX`, field lines in the trailer section | 100 | `ChunkedError` |
| `REQUEST_HEADERS_MAX`, header lines `write_request_head` writes | 100 | `RequestError::TooManyHeaders` |
| `DECODED_STEP_BYTES_MAX`, decoded bytes one `Gunzip::decode` appends | 32,768 bytes | none: the caller calls again |
| `DECODE_PASSES_MAX`, decoder passes in one `Gunzip::decode` | 64 | none: the caller calls again |
| `DECODED_BYTES_FREE`, decoded bytes a body may reach at any ratio | 1,048,576 bytes | `CodingError::TooLarge` |
| `DECODED_PER_WIRE_MAX`, decoded bytes per encoded byte past that | 128 | `CodingError::TooLarge` |

`parse_head` reads at most `HEAD_BYTES_MAX` of its input, so a caller can hand it a buffer of any length. A chunk's data length comes from the peer, so the decoder never allocates from it: it appends the bytes it was given.

## Differences from httparse and hyper

Each place where http1 refuses an input that httparse or hyper accepts, or accepts one they refuse:

| Input | httparse or hyper | http1 | Why |
| --- | --- | --- | --- |
| Status code 000 to 099 | httparse reads it; hyper refuses it | refuses (`Status`) | hyper's `StatusCode` takes 100 to 999 |
| Response head over 65,536 bytes | hyper reads heads up to its 417,792-byte buffer | refuses (`TooLarge`) | http1's bound; RPC responses carry their data in the body |
| Chunk size with more than 16 hex digits, leading zeros included | hyper reads it while the value fits in 64 bits | refuses | the Lean proof's grammar caps the digits, and 16 hex digits hold every `u64` |
| Chunk-size line over 4,096 bytes | hyper bounds the extensions of the whole body at 16 KiB instead | refuses | a bound per line keeps the decoder's state small; http1 also applies hyper's bound on the whole body |
| Extension bytes outside `chunk-ext`, such as `;a=b c` or `;a="b` | hyper reads every byte but LF up to the CR as an ignored extension | refuses | section 7.1.1's grammar |
| Request target with `"`, `<`, `>`, `\`, `^`, a backtick, `{`, `|` or `}` | hyper's `http::Uri` refuses it | writes it | the check refuses only bytes that could break the request line: controls, spaces and bytes from 0x80 |
| A 2xx response to CONNECT | hyper reads it as an upgrade with no body | frames it by its headers | `framing` knows only whether the request was HEAD, so a caller that sends CONNECT reads its 2xx answer as the start of the tunnel |

Two differences change no outcome. httparse's `HeaderName`, `HeaderValue` and `NewLine` errors all become `HeadError::Header`, as hyper maps them. For a body that runs until the close, hyper's keep-alive flag can stay set, but hyper closes the connection at the body's end, so `framing` reports `false`.

## Assurance

- **Known-answer vectors.** `crates/http1/tests/vectors.rs` holds whole, partial and malformed response heads with httparse's answers, and the head bounds at `HEAD_BYTES_MAX` and `HEADERS_MAX`. It reads interim responses before a final one. Its framing and keep-alive cases come from hyper's `Client::decoder` tests: duplicate and conflicting `Content-Length`, `Transfer-Encoding` order, HTTP/1.0 and `Connection` tokens. It feeds chunked bodies in every piece size, checks the chunk-line and trailer bounds, and writes request heads, refused inputs and chunk sizes. It reads whole responses through the typed reader in every piece size: interim heads, HEAD requests, 101, 204, chunked and length bodies, bodies that run until the close, and truncated bodies. Run them with `cargo test -p http1`.
- **Differential fuzzing.** `fuzz/` is a cargo-fuzz workspace. The `head` target compares `parse_head` with httparse 1.10.1's `Response::parse` with 100 header slots, on the whole input and on a prefix. It compares complete, partial or error, the error's kind, the status, the minor version, every header name and value, and the bytes taken. The differences in the preceding table are the only ones it allows. For each complete head it also runs the typed reader for GET and HEAD, and checks its head, its framing and the body it reads in pieces against `parse_head`, `framing` and the framing's rules. The `chunked` target compares `ChunkedDecoder` with a model of the grammar in `fuzz/src/model.rs`, on the whole input and on pieces whose sizes a seed byte picks. It also checks that bodies `write_chunk` wrote decode to their data. Each body the decoder reads whole goes to hyper 1.13's client after a chunked response head, over an in-memory wire, and hyper must read the same data from it, so http1 accepts no body that hyper refuses. Bodies that http1 refuses and hyper reads are counted as `chunked stricter than hyper`. The `gunzip` target compares `Gunzip`, fed in pieces whose sizes a seed picks, with flate2 1.1.11's `MultiGzDecoder` on zlib-rs. Its streams are one to three members that flate2 wrote at a random level, with a random name, comment and extra field, some of them megabytes of zeros, then cut, with a bit flipped, or followed by other bytes; and the fuzzer's bytes. Both must decode the same bytes as far as both go, and agree on a whole body, a truncated one and a corrupt one. flate2 reads a whole gzip header or trailer before it checks it, so a cut header or trailer that zlib already refuses is truncated to flate2 and corrupt to `Gunzip`; the target allows that. It also checks each step's bound and the decoded-size bound at four ratios. Run them from `fuzz/` with `cargo +nightly fuzz run --fuzz-dir . head`, `cargo +nightly fuzz run --fuzz-dir . chunked` and `cargo +nightly fuzz run --fuzz-dir . gunzip`. `cargo run --release --example replay -- <seed> <inputs>` replays the committed inputs and inputs generated from the seed, twice, and checks that both runs give the same digest.
- **Kani proofs.** `crates/http1/src/head/proofs.rs` holds three proofs of the head parser, run with `cargo kani` in `crates/http1`. On inputs of up to 16 bytes, the status-line reader accepts exactly the status-line grammar and reads its version and status. On the same inputs its outcome depends on its own bytes alone: as bytes arrive, an error stays the same error and a complete line stays the same line. On inputs of up to 10 bytes, a header line has the same property; its name is token bytes, and its value holds only value bytes, with no space or tab at either end. Kani's unwinding doesn't finish on a whole head of several lines, so the loop over header lines is checked by the differential fuzzing on whole inputs and their prefixes instead. The crate has no `unsafe`.
- **Lean proofs.** `crates/http1/lean/` holds the crate as Charon and Aeneas extract it: `parse_head`, `framing`, `AwaitingHead::read`, `BodyReader::read`, `write_request_head`, `write_chunk` and the chunked decoder. The specifications are written from the standards, with section numbers. Each place where the crate departs from them is a named definition. The files are `Http1/Spec/Head.lean` (RFC 9112 sections 2 to 5, RFC 9110 sections 5.5 and 5.6), `Http1/Spec/Framing.lean` (RFC 9112 sections 6 and 9.3, RFC 9110 sections 7.6.1 and 8.6), `Http1/Spec/Request.lean` (RFC 9112 sections 3 and 5) and `Http1/Spec/Chunked.lean` (RFC 9112 section 7.1). The theorems hold for every input:
  - `parse_head_spec` and `parse_head_grammar`: `parse_head` returns a head exactly when a head of the grammar within both bounds starts the input. The head has the input's version, status, lowercased names, trimmed values and length. `None` comes only when the input is shorter than `HEAD_BYTES_MAX` and some longer input is a head. Otherwise it returns the exact error, which further bytes leave as it is. `parseHead_headers_max`, `parseHead_reads` and `parseHead_head_bytes_max` state the two bounds.
  - `framing_spec`: `framing` is section 6.3's rules and the `Connection` options over the head's fields.
  - `awaiting_head_read_spec` and `body_read_spec`: the typed reader is these composed. A body reader appends exactly the body's data and ends at the body's last byte. A chunked body is read by `decode_spec`.
  - `write_request_head_spec`: the output is a request head whose fields are exactly the ones given. No input can put a CR, LF or NUL into it. On an error, `out` is unchanged.
  - `write_chunk_spec` and `written_body_decodes`: a body that `write_chunk` and `write_last_chunk` write decodes to its data.
  - `decode_spec` and `new_spec`: the chunked decoder is the byte automaton of `Http1/Spec/Chunked.lean`, from every state it reaches and for every split of the input. Hex digits are ct-hex's `nibble`, proved in ct-hex's package.

  The crate has no target `cfg`, and Aeneas's `usize` has the target's width as a parameter, so every theorem holds on each release target, with one exception. Charon sizes the size-line buffer of `write_chunk` from the host's `usize::BITS`, so `write_chunk` has a second extraction for the 32-bit targets (wasm32, armv7 and i686), `Http1/Wasm32/Funs.lean`. Its theorems are `wasm32.write_chunk_spec`, `wasm32.written_body_decodes` and `write_chunk_appends_chunk`, which states both widths. The axiom audit allows only Lean's three standard axioms. Run `./check.sh` in that directory; it also compares the extraction with the committed files. The head parser, `framing` and the writers are written as index loops with no closures, so that Charon and Aeneas can translate them. `write_request_head` walks its fields through a private generic trait, because Aeneas can't translate a loop over a slice of borrowed pairs.
- **Benchmark.** `cargo run --release --example bench` in `fuzz/` times http1 beside hyper 1.13. It runs whole exchanges, a request and its response, through hyper's client connection and through http1's writer and typed reader, over an in-memory wire that hands out the response in pieces. Its responses are a small JSON-RPC answer, a body in 4,096-byte chunks and a body with a length. It also times a JSON-RPC response head against hyper's head path, and a chunked body against a loop over httparse's `parse_chunk_size`. `cargo run --release --example gunzip -- <body.gz>` decodes a gzip body in 16 KiB pieces through `Gunzip` and through flate2's `MultiGzDecoder` and prints the best time and the peak heap of each.

## Sources

The head parser is the relayer's port of the httparse response parser, under httparse's MIT license (`LICENSE-MIT-httparse`). `framing` is the relayer's port of hyper's `Client::decoder`, under hyper's MIT license (`LICENSE-MIT-hyper`). The chunked decoder, its Lean development and the shape of the Kani proofs come from the SDK's HTTP crate.
