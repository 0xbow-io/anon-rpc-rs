# Changelog

## [Unreleased]

The http1 library has no release, and its API might change before 0.1.0.

### Added

- `SET_BY_CLIENT` and `set_by_client`, the request fields a client writes itself or drops as hop-by-hop, so `anon-rpc` and the browser worker drop the same ones.
- `offers_gzip`, `is_gzip` and `Gunzip`, which ask for a gzip response body when the caller leaves the coding open and decode it as it arrives, member after member, through a 32 KiB window, with `CodingError` for a corrupt, truncated or too large body. The `gunzip` fuzz target compares it with flate2's `MultiGzDecoder`.
- `AwaitingHead`, `HeadRead`, `Body`, `BodyReader`, `BodyEnd` and `BodyError`, a response reader in typed states: it skips interim responses, frames the final one, and reads its body up to its last byte.
- `parse_head`, `ResponseHead` and `HeadError`, which read a response head as httparse 1.10.1 and hyper 1.13's client read it, under `HEAD_BYTES_MAX` and `HEADERS_MAX`.
- `ResponseHead::headers` and `ResponseHead::values`, which give its header lines, and `ResponseHead::is_interim`, which names the 1xx responses that hyper skips.
- `framing` and `BodyFraming`, which decide how a response body ends and whether the connection stays open, as hyper's client decides it.
- `ChunkedDecoder` and `ChunkedError`, the SDK's chunked body decoder, under `CHUNK_LINE_BYTES_MAX` and `TRAILER_BYTES_MAX`.
- `write_request_head`, `write_chunk`, `write_last_chunk` and `RequestError`, which write a request head and a chunked request body.
- `ResponseHead::header_count` and `ResponseHead::header`, which read a field by index, so a caller can keep the parsed head as its header storage.
- `BodyReader::unframed_bytes` and `BodyReader::took`, so a caller reads a body with a length, or one that runs to the close, straight into its own buffer.
- `EXTENSION_BYTES_MAX` and `TRAILER_FIELDS_MAX`, hyper 1.13's bounds on a chunked body's extensions and trailer lines.

### Changed

- `ChunkedDecoder` refuses a chunked body outside RFC 9112 section 7.1's grammar: a bare LF, a CR before any byte but LF, malformed chunk extensions, and trailer lines that aren't field lines. `TRAILER_BYTES_MAX` is 16,383 bytes, as hyper bounds it.
