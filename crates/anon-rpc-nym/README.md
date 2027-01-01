# anon-rpc-nym

A sans-I/O, `no_std` + `alloc` client for the [Nym mixnet](https://nym.com). It follows `nymtech/nym` at `053a6e54c18c2dbe81a3bb22889266f64bb425d2` byte for byte. The crate does no I/O: [`anon-rpc-nym-native`](../anon-rpc-nym-native/) drives it, and [`anon-rpc-nym-sim`](../anon-rpc-nym-sim/) runs it against a simulated network.

## Modules

A request passes down these modules, and its reply comes back up:

| Module | Role |
| --- | --- |
| `tunnel` | One client: a gateway session, an exit, and the IP packets between them. |
| `exit` | The frames of an IP packet router, the exit that forwards IP packets, in versions 9 and 10. |
| `reply` | The reply blocks (single-use return routes) that the exit answers through, and how many it holds. |
| `mix` | The send queue, acknowledgements, resends and cover traffic. |
| `lateness` | How long an acknowledgement can take before a fragment is sent again, from how late cover packets return. |
| `fragment`, `packet`, `message` | The split of a message into fixed-size packets, and their contents. |
| `sphinx`, `lioness`, `crypt` | The Sphinx packet format, version 0.1.3, and its payload cipher. |
| `route` | The choice of gateway, mix nodes and exit from the directory. |
| `link`, `gateway` | The WebSocket to the entry gateway, its handshake, and its encrypted requests. |
| `dns` | A DNS query, and the check of its answer. |
| `dir` | The signed network directory, which [its README](src/dir/README.md) describes. |
| `kind` | The kinds of failure. |

Every loop, queue and buffer has a named bound, and the crate checks a length from a peer before it allocates.

## Differences from the official client

- The directory needs two of the network's three signers, and every record is checked against their signatures. The official client trusts one unsigned API answer.
- The wait for an acknowledgement follows the lateness that cover packets measure, so a slow route doesn't cause needless resends.
- When acknowledgements queue for more than 600 ms above the least delay seen, the client sends at three quarters of the rate that the mixnet acknowledges, and then speeds up again step by step. The pace never falls below a sixth of the full one.
- When the gateway link delivers nothing for a second and then resumes, the client moves every resend back by the length of the silence, so a pause doesn't count as loss or as a queue.
- A key rotation overlaps: the client sends the exit fresh reply blocks before the old keys expire.
- Requests carry no User-Agent from the client.

## Checks

| Check | Command, from the repository root |
| --- | --- |
| Seeded simulation | `cargo test --release -p anon-rpc-nym-sim --test seeds` |
| Packets against the official crates | `NYM_COMMIT=053a6e54c18c2dbe81a3bb22889266f64bb425d2 cargo run --release --manifest-path crates/anon-rpc-nym/oracle/Cargo.toml --bin packets` |
| Gateway sessions and exit frames against the official crates | `cargo run --release --manifest-path crates/anon-rpc-nym/oracle/Cargo.toml --bin sessions` |
| Directories, honest and dishonest, from recorded signed snapshots | `cargo run --release --manifest-path crates/anon-rpc-nym/oracle/Cargo.toml --bin dir_replay -- crates/anon-rpc-nym/oracle/dir_vectors/27266600 crates/anon-rpc-nym/oracle/dir_vectors/27266500` |
| Fuzzing | `cargo +nightly fuzz run --fuzz-dir crates/anon-rpc-nym/fuzz TARGET` |

The fuzz targets cover the directory (`dir_payload`, `dir_ics23`, `dir_lthash`, `dir_records`), DNS answers against hickory-proto (`dns`), exit frames (`exit_frame`), the gateway handshake (`gateway_text`) and the contents of packets (`packet_content`).

`oracle/` and `fuzz/` are side workspaces with lockfiles of their own, and the only places where third-party crates appear.
