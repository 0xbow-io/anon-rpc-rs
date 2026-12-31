# Changelog

## [Unreleased]

The websocket library has no release, and its API might change before 0.1.0.

### Added

- `open`, `Target`, `Scheme`, `Opening`, `Upgrade` and `HandshakeError`, the client's opening handshake in typed states: `open` writes the request for a host, port and path with the caller's 16-byte nonce, and `Opening::read_response` checks the server's 101 response through http1's head parser.
- `Connection`, `Event`, `Received` and `ReceiveError`, a frame reader that takes its input in any split, reassembles fragmented messages, checks text as UTF-8, owes a pong for each ping and runs the closing handshake, under `FRAME_BYTES_MAX` and `MESSAGE_BYTES_MAX`.
- `Connection::send_binary`, `send_text`, `send_binary_in_place`, `ping`, `close` and `poll_transmit`, and `SendError`, which write masked client frames into the caller's buffer with the caller's mask key.
- `key_for`, `accept_for`, `frame_len`, `close_code_is_valid` and `header`, the codec's building blocks.
