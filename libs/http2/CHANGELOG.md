# Changelog

## [Unreleased]

The http2 library has no release, and its API might change before 0.1.0.

### Added

- `Connection`, an HTTP/2 client connection after RFC 9113: it writes the preface, requests and request bodies, reads responses, bodies and trailers, and keeps flow control, SETTINGS, PING, RST_STREAM and GOAWAY under named bounds.
- `Request`, `Opened`, `RequestBody`, `BodySent` and `OpenError`, which open a stream and send its body only through the stream's token.
- `Event`, `StreamError`, `Violation` and `Failed`, which report what the server sent and why a stream or the connection ended.
- `hpack::Decoder`, `hpack::Encoder` and `Fields`, HPACK after RFC 7541 with Huffman coding.
- `RequestBody::stream`, the stream a body belongs to.

### Changed

- `REQUEST_FIELDS_MAX` is 101, so a request with 100 headers and a `content-length` opens.
- A header block's field list reserves room for the block once, and an HPACK table reserves 256 bytes and 8 entries on its first insert, so decoding a response head grows no buffer step by step.
