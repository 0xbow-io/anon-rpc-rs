# tcpip

tcpip is a sans-I/O userspace TCP/IP client for a mixnet's IP packet router. The router gives the client one IPv4 address, one IPv6 address and an MTU, and carries whole IP packets. The client speaks IPv4, IPv6, ICMP, ICMPv6, TCP and UDP over them. It owns no socket, clock or random source: the caller hands it packets, the time in nanoseconds and a 32-byte seed, and takes packets back out.

The package is `tcpip-client` and the library is `tcpip`. It is `no_std` with `alloc`. Its one dependency is `ct-wipe`, which wipes the key behind its port and sequence numbers when the stack drops.

## Use

```rust
let mut stack = tcpip::Stack::new(tcpip::Config::new(), addresses, &seed, now)?;
let id = stack.connect(remote, now)?;
// Each turn of the caller's loop:
stack.receive(&packet_from_router, now)?;          // any number of times
while let Some(n) = stack.poll_transmit(&mut buffer, now) { send(&buffer[..n]); }
while let Some(id) = stack.poll_changed() { /* read stream_state, recv, send */ }
let wake_at = stack.next_deadline();                // u64::MAX: nothing pending
```

- `connect` opens a stream. `stream_state` tells apart `Connecting`, `Open`, `PeerClosed`, `Refused`, `Reset`, `Unreachable` and `TimedOut`.
- `send` copies what fits in the send buffer and returns the count, 0 when it is full. `send_capacity` gives the room.
- `recv` lends the bytes that are ready and `consume(id, n)` releases them, so the caller reads without a copy.
- `finish` sends a FIN after the queued data, `reset` sends a RST, and `close` releases the handle once the caller is done with it.
- `ping` sends an ICMP or ICMPv6 echo request, and `poll_echo` reports its reply or its timeout.
- `udp_bind`, `udp_send`, `udp_recv` and `udp_close` carry DNS. A socket queues at most `UDP_QUEUE_DATAGRAMS_MAX` datagrams and refuses the rest until the caller reads.
- `set_addresses` takes a new address set from the router and ends every stream on the old one.
- `local_port`, `tcp_state`, `stats` and `memory_bytes` are for diagnostics.

`receive` returns `Accepted` or a typed `Refused`, such as `Checksum`, `Fragment`, `ExtensionHeader`, `NotForUs`, `AckUnacceptable` or `QueueFull`. `poll_transmit` sends data before a pure ACK, and ACKs that wait for a slot merge into one.

## Design

### IP

- IPv4 and IPv6 headers are checked: version, lengths and, for IPv4, the header checksum. TCP, UDP and ICMP checksums are checked over the pseudo-header.
- Fragments are refused. A router that delivers whole packets never sends one, and reassembly is a denial-of-service surface.
- IPv6 extension headers are refused with `Refused::ExtensionHeader`.
- ICMP and ICMPv6 errors are matched to their stream by the quoted header, and only when the quoted sequence number is in flight. Packet Too Big lowers the stream's MSS. Port and host unreachable end a connecting stream as `Unreachable` and are kept as a soft error on an open one.

### TCP

The client implements RFC 9293 active open, close and reset.

- SYN options: MSS from the MTU, window scale and SACK permitted. No timestamps.
- Receiving: out-of-order data is kept in up to `RANGES_MAX` ranges, and SACK blocks and D-SACK are reported.
- Sending: RACK-style loss detection with an adaptive reorder window, RFC 6675 pipe, a NewReno-style recovery that ends at the recovery point, and an initial window of ten segments. After a timeout, data the peer SACKs opens the window as an ACK does.
- Timers: the RFC 6298 retransmission timer with Karn's rule, exponential back-off and `DATA_RETRIES_MAX`; zero-window probes with back-off and `PERSIST_PROBES_MAX`; keep-alive; and TIME-WAIT, which answers a retransmitted FIN and holds the port.
- Defences: ISNs and ephemeral ports come from a ChaCha20 stream keyed by the caller's seed. RFC 5961: only an exactly placed RST resets; an in-window SYN or a RST that is close but not exact draws a challenge ACK, at most `UNACCEPTABLE_ACKS_PER_SECOND`. In SYN-SENT, an ACK for something never sent draws a RST at its acknowledgment number, as RFC 9293 3.10.7.3 asks.
- Every queue and buffer has a named bound. The send and receive buffers take 4 KiB pages as data arrives and give them back as the caller reads, so an idle stream costs about 6.5 KiB and whole missing pages cost nothing.
- The MTU is 1,280 to 4,096 bytes, so a segment touches at most two pages.

### Tuning for a mixnet

A mixnet path has an RTT of 0.5 to 3 s, reorders and loses packets, has an MTU of 1280 to 1500, and charges per packet. The tuning differs from smoltcp's defaults, which upstream Nym uses unchanged in `common/smol-core` (smoltcp 0.13.1 through tokio-smoltcp), and from Nym's wasm fork (smoltcp 0.12 at rev `62ac5b8b`) as follows:

| Setting | tcpip | smoltcp 0.13.1 | Nym fork | Why |
|---|---|---|---|---|
| Initial RTO | 4 s | 1 s | 2 s RTT estimate | No spurious first retransmission on a 1 to 2 s RTT. |
| RTO minimum and maximum | 1 s, 60 s | 1 s, 60 s | 10 ms, 10 s | A 10 ms floor retransmits on every jitter spike; a 10 s ceiling gives up too soon on a 3 s path. |
| Delayed ACK | every 4 segments or 200 ms | 10 ms | 10 ms | Each pure ACK costs a mix packet. |
| Duplicate data | ACKed on the delayed-ACK timer, with a D-SACK | ACKed at once | ACKed at once | A spurious retransmission does not need two packets back. |
| Loss detection | RACK with SACK | duplicate ACKs | duplicate ACKs | Reordering on a mixnet looks like loss to a duplicate-ACK counter. |
| Congestion control | NewReno with RFC 6675 pipe | none | none | Without it, a burst of 512 KiB overruns the router. |
| Nagle | off | on | on | Requests are small and latency-bound. |
| Receive window | 512 KiB, allocated on demand | 512 KiB, allocated at connect | 64 KiB, allocated at connect | Same throughput as native Nym, without the memory up front. |
| Keep-alive | 30 s idle, 10 s apart, 5 probes | off | 10 s | Notices a dead router path without a per-packet cost while busy. |

### The smoltcp defects the differential run found

- smoltcp's keep-alive probe carries one garbage byte at the sequence number of its FIN. A receiver that has not yet seen the FIN takes it as data.
- The Nym fork's server stalls in LAST-ACK: it never retransmits a lost data segment and only answers the client's probes with bare ACKs. Vanilla 0.13.1 does not.

## Checks

The crate has no unit tests. Its checks are:

- **Packet vectors** (`tests/vectors.rs`): the RFC 1071 example, an IPv4 header checksum, the RFC 8439 ChaCha20 block, and SYN, SYN-ACK, UDP-over-IPv6 and ICMPv6 echo packets built by `vectors/generate.py`, which shares no code with the crate.
- **Seeded simulation** (`src/sim`, `tests/seeds.rs`, feature `sim`): the stack against a model peer over a path with loss, duplication, reordering, corruption, jitter, pacing, Packet Too Big, zero windows, resets, address changes, an off-path attacker and a UDP reader that falls behind. An observer checks byte-exact delivery, progress, each RFC rule and the ACK budget. Each of the 33 canaries in `sim::CANARIES` breaks one rule and is shown failing a committed seed. `cargo test -p tcpip-client --features sim --test seeds` runs the committed seeds; the ignored `hunt`, `find_seeds` and `one` tests search, re-pick and trace.
- **Differential run** (`fuzz/examples/differential.rs`): our client against smoltcp 0.13.1 and the Nym fork as servers, over a lossy, paced, jittered link, with downloads and echoes.
- **Fuzz targets** (`fuzz/fuzz_targets`): `receive` drives an open stream with segments built from the input and checks every output against smoltcp's wire parser and every delivered byte against the sender's; `wire` parses each input with both stacks and requires the same reading, with each allowed difference named.
- **Lean proofs** (`crates/tcpip/lean`): on the Aeneas extraction of `src/seq.rs`, the RFC 1982 order and its wrap-around laws; on the extraction of the checksum's folds, that each keeps the residue modulo 0xffff and keeps a non-zero total non-zero, so `verifies` holds exactly for a correct checksum; and, on a hand transcription of the eight-byte loop in `checksum::sum`, that it agrees with RFC 1071's 16-bit sum modulo 0xffff. `sum` itself is not extracted, because Charon has no model of `as_chunks`.
- **Bench** (`fuzz/examples/bench.rs`, `fuzz/examples/cpu.rs`): packets, completion time and peak heap for a download at 1 s RTT, and CPU per packet on a recorded replay, against both smoltcp builds. The `cpu` example takes `paced` as its fourth argument to replay a reordered download.
