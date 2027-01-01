# anon-rpc-nox

A sans-I/O, `no_std` + `alloc` client for the Nox demo network: ten nodes that
one team runs, with membership on `NoxRegistry` on Arbitrum Sepolia. It follows
hisoka-io/nox at `f8bb9f72fbaf5b9621889eeb6a05dcc92797cabb` byte for byte. The
crate does no I/O; `anon-rpc-nox-native` drives it.

## Design

| Module | Role |
| --- | --- |
| `sphinx`, `lioness` | 32,768-byte Sphinx packets (472-byte header, SHA-256 PoW, Lioness over SHA-256 and ChaCha20). `node` peels as a relay does. The PoW difficulty is at most `DIFFICULTY_MAX` (16), the cap the upstream TypeScript client adopts from a seed. |
| `surb` | Version 2 reply blocks, their recovery keys, and the keyed BLAKE3 reply tag checked in constant time. |
| `bincode`, `payload` | The upstream bincode 1 fixint codecs: `AnonymousRequest`, `ServiceResponse`, fragments, `TunnelRequestV1` and `TunnelReplyV1` with all 15 reject codes. |
| `claim` | The claim request body and the binary claim batch, with `retain` and `ack`. Reply ids are `reply-0-<32 lowercase hex>`. |
| `json`, `abi`, `topology`, `directory` | A bounded JSON reader, the seed API's schema 2, the `relayers`/`getNodeRole`/count/fingerprint batch, and `verify`: both providers agree, or one provider confirms a seed equal to the pinned snapshot. The chain does not hold the seed's PoW difficulty, so a seed that asks for more than `DIFFICULTY_MAX` is `DirectoryUntrusted`, and a stored directory past it does not load. Failures are `DirectoryUnavailable`, `DirectoryUntrusted` and `DirectoryStale`. |
| `pinned` | The snapshot that `anon-rpc-nox-native/examples/pin.rs` writes after both providers confirm it. |
| `route` | One HTTPS entry, one mix and one `tunnel_v1` exit forward; replies come back through a second mix to the same entry. |
| `tunnel` | `tunnel_v1` stop and wait: one unconfirmed seq, copies from `ack_offset` after an RTT-based silence and on gaps, and a new ask on `NeedSurbs` or `Expired`; reopen on a retryable refusal of seq 0. Only silence and gaps count toward `COPIES_MAX`; an exit that answers and asks for more reply blocks does not. A tunnel stops listening at end of stream, with a full inbox, or after `RELISTENS_MAX` empty listens, and `deadline()` then names no listen time. |
| `exit_rules` | The exit's target and ClientHello rules. Seq 0 carries exactly one ClientHello, and a hello the exit would refuse fails locally with `ExitRefused`. |
| `client` | One `Client` per isolation key: route, reply blocks, tunnels, packet queue and claims. After a silent tunnel failure it picks a new exit and avoids the failed route's two mixes. When a gateway connection is lost, it sends the unanswered exchanges again, tries another entry after the second loss in a row, and keeps claiming the reply blocks that lead back through the old one. A tunnel fails with `GatewayUnavailable` when no entry has taken its packets for `LINK_LOST_MS`. Time that a packet waits for an entry doesn't count against the exit. Of its `CLAIMS_MAX` claims, at most `CLAIMS_LONG_MAX` wait long at the entry node, so quiet tunnels leave room to claim another tunnel's replies. |
| `kind` | The 11 failure kinds. |

Every loop, queue and buffer has a named bound and a typed error; no length a
peer sends sizes an allocation before it is checked.

## Checks

| Check | Command |
| --- | --- |
| Vectors from nox-crypto and nox-core | `cargo test -p anon-rpc-nox --features node --test vectors --test codecs` |
| Regenerate the vectors | `cd fuzz && cargo run --release --example vectors > ../tests/vectors/nox.txt` |
| Differential fuzzing | `cd fuzz && cargo +nightly fuzz run --fuzz-dir . -O <target>` |
| Build and peel bench | `cd fuzz && cargo run --release --example bench` |
| `no_std` build | `cargo build -p anon-rpc-nox --target thumbv7em-none-eabihf` |
| Seeded simulation | see `anon-rpc-nox-sim` |

`fuzz/` is a side workspace with its own `Cargo.lock`; it is the only place
third-party crates appear. Its targets: `sphinx_peel` against nox-crypto,
`service_response`, `tunnel_reply` and `relayer_padded` against nox-core,
`seed_json` against serde_json, and `reply_open`, `claim_batch`,
`registry_view` and `directory_store` as round trips that must not panic.
