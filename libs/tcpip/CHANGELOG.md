# Changelog

## [Unreleased]

The tcpip library has no release, and its API might change before 0.1.0.

### Added

- `Stack`, a sans-I/O TCP/IP client for one IPv4 address, one IPv6 address and an MTU: `receive`, `poll_transmit`, `next_deadline` and `poll_changed`, with `Config`, `Addresses`, `Stats` and the typed `Refused`.
- TCP streams: `connect`, `send`, `send_capacity`, `recv`, `consume`, `finish`, `reset`, `close`, `stream_state` and `StreamState`, with SACK, window scaling, RACK loss detection, congestion control, keep-alive, TIME-WAIT and RFC 5961's defences, tuned for a mixnet's RTT and per-packet cost.
- `is_bare_ack`, which tells whether a packet is a TCP acknowledgement with no data and no SYN, FIN or RST, so a caller can skip the resend of one.
- `ping` and `poll_echo`, ICMP and ICMPv6 echo with `ECHO_TIMEOUT_MS`.
- `udp_bind`, `udp_send`, `udp_recv` and `udp_close`, UDP sockets for DNS under `UDP_SOCKETS_MAX` and `UDP_QUEUE_DATAGRAMS_MAX`.
- `set_addresses`, which takes a new address set from the router and ends the streams on the old one.
- The `sim` feature: the seeded simulator, its model peer and the canaries in `sim::CANARIES`.
