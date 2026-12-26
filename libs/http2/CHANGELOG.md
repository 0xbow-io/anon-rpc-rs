# Changelog

## [Unreleased]

The http2 library has no release, and its API might change before 0.1.0.

### Added

- `Connection`, an HTTP/2 client connection after RFC 9113: it writes the preface, requests and request bodies, reads responses, bodies and trailers, and keeps flow control, SETTINGS, PING, RST_STREAM and GOAWAY under named bounds.
- `Request`, `Opened`, `RequestBody`, `BodySent` and `OpenError`, which open a stream and send its body only through the stream's token.
- `Event`, `StreamError`, `Violation` and `Failed`, which report what the server sent and why a stream or the connection ended.
- `hpack::Decoder`, `hpack::Encoder` and `Fields`, HPACK after RFC 7541 with Huffman coding.
- `RequestBody::stream`, the stream a body belongs to.
- `Connection::spare_bytes` and `SPARE_FIELDS_BYTES_MAX`.
- `Sent` and `Loss`, the rule for when a request may go again, with no I/O.

### Changed

- Padding returns window without counting towards a stream's doubling, so a server can't grow an unread stream's window by padding its DATA.
- A WINDOW_UPDATE or late DATA frame counts as progress only while it spends at least `PROGRESS_BYTES_MIN` of what the client sent or left open.
- A stream's window starts at 131,072 bytes and doubles to `STREAM_WINDOW_BYTES_MAX`, 1,048,576, as its reader takes data, so a hostile server can make a connection hold far less than 100 MiB.
- The idle-frame allowance refills by one each `IDLE_REFILL_MS`, passed in through the new `Connection::advance`. A WINDOW_UPDATE counts as progress while sent DATA waits for window, and DATA on a stream the client reset counts as progress up to the window that stream left open.
- A header block that copies more than `hpack::copied_bytes_max` bytes fails with the new `HpackError::Expansion`, and `Decoded::copied_bytes` reports the count.
- A frame counts toward `IDLE_FRAMES_MAX` unless it changes an open stream or the connection. A repeated GOAWAY, a HEADERS frame that leaves its block open, a CONTINUATION before the last and a WINDOW_UPDATE with no sent DATA to credit no longer reset the count.
- Once a field list is past its bound, the decoder copies only the fields that enter the HPACK table, so an indexed field repeated through a block costs no copy.
- A response that carries `te` with a value other than `trailers` is malformed.
- DATA with bytes on a response to HEAD, or to a 204 or 304, is malformed.
- A connection keeps a spare field buffer of at most `SPARE_FIELDS_BYTES_MAX` between header blocks, so one large trailer block leaves no large buffer behind.
- Connection window returns as DATA arrives, and `consumed` returns only the stream's window, so unread bodies on some streams never stop the others.
- `REQUEST_FIELDS_MAX` is 101, so a request with 100 headers and a `content-length` opens.
- A header block's field list reserves room for the block once, and an HPACK table reserves 256 bytes and 8 entries on its first insert, so decoding a response head grows no buffer step by step.
