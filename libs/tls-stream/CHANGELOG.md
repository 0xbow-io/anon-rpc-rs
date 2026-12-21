# Changelog

## [Unreleased]

The tls-stream library has no release, and its API might change before 0.1.0.

### Added

- `connect` and `TlsStream`: a TLS 1.3 client from `libs/tls` over a `poll-loop` `ByteStream`, with a hybrid `X25519MLKEM768` key share, ALPN `http/1.1` and `close_notify` on close.
- `TlsConfig`, with `mozilla` for the bundled roots of `webpki-root-certs` 1.0.12 and `from_der_roots` for a bundle of DER certificates.
- `TlsError`, with `is_protocol_violation` and a conversion to `NetError`.
- `ROOTS_MAX`, `HANDSHAKE_BYTES_MAX`, `PLAINTEXT_CHUNK_BYTES`, `INCOMING_BYTES`, `INCOMING_BYTES_MAX` and `STEPS_PER_POLL_MAX`, with a typed error at each bound that the server controls.
- The `sim` feature: `sim::arm` and `sim::CANARIES`, the defects the simulation seeds must catch.
- `TlsStream::poll_read_into`, which lends the caller's `Vec` to the session: it decrypts straight into it and keeps filling while plaintext is ready.
- `connect_known` and `TlsStream::take_learned`: a handshake that presents a chain an earlier full check passed, for the same name under the same roots and inside the chain's validity, skips the path check.

### Changed

- A handshake draws its random bytes from a 256-byte pool filled once per session, where it asked the seam five times.
- A copied read starts its buffer at 4 KiB and widens it to a full record only after a read fills it, so an idle connection holds less.
