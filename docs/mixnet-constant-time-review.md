# Constant-time review of the Nym and Nox clients

This review covers the operations of `anon-rpc-nym` and `anon-rpc-nox` on a secret: building Sphinx packets and reply blocks, opening replies and acknowledgements, and the Nym gateway session. For each branch, loop bound, early return and comparison on those paths, it gives the data that decides it and whether that data is secret. It then gives the results of a dudect timing test of the packet code.

The first-party libraries supply the primitives, and each library's review covers them: X25519 and scalar arithmetic (`ecc`), HMAC-SHA-256 and HKDF (`sha2`), SHAKE256 (`keccak`), AES and ChaCha20 (`aead`), and `ct-choice`. BLAKE2 and BLAKE3 (`blake`) combine words with additions, rotations and exclusive ors, and read no table. The [review of the Tor client](tor-constant-time-review.md) covers TLS and the guard for data-independent timing.

Secret data is:

- The client's X25519 keys, each packet's ephemeral secret, and every shared secret and key derived from them.
- The seeds and output of the random generators.
- The keys of reply blocks and acknowledgements, and the Nym gateway's session key.
- The plaintext of packets until it reaches the TLS client.

Public data is the member directory and every key in it, the route's length, every packet on the wire, the number of packets, and whether a packet or reply was accepted. The route itself is hidden from the network, but it isn't hidden from this device.

## Nym

These items decide control flow in the Nym client:

| Item | Decided by | Secret? |
| --- | --- | --- |
| `sphinx::header`, `filler`, `wrap`, `xor`: the hop and byte loops | fixed lengths | no |
| `sphinx::seal_payload`, `lioness::encrypt` and `decrypt` | the payload's fixed length | no |
| `gateway::Session::seal` and `open`: the frame's kind and length | the frame on the wire | no |
| `gateway::Session::open`: the tag check of AES-256-GCM-SIV | the verdict | no (the result) |
| `reply::ReplyKeys::take`: the search for a key by its digest | the digest that the reply carries on the wire | no |
| `mix::Mix::on_ack`: the search for a sent fragment by its identifier | the identifier, which the client then acts on | no (the result) |
| `mix::Mix::on_stranger`: comparing a returned packet with the cover content | the content, which is a public constant for cover and the sender's own choice otherwise | no |
| `sphinx::unpad`: the scan for the end of the padding | the length of a message that the caller is about to receive | no (the result) |
| `rng::Drbg`: the number of draws for a delay or an index | generator output that is discarded when it is refused | no |

## Nox

These items decide control flow in the Nox client:

| Item | Decided by | Secret? |
| --- | --- | --- |
| `sphinx::build_header`, `filler`, `shared_secrets`: the hop loops | the route's length | no |
| `sphinx::Header::solve`: the number of nonces tried | the finished header, which goes out on the wire | no |
| `lioness::encrypt` and `decrypt` | the body's fixed length | no |
| `surb::unpadded_len`: the scan for the padding marker | the body's fixed length; the scan reads every octet and selects with masks | no |
| `surb::Recovery::open`: refusing a body with no marker | the verdict | no (the result) |
| `surb::Recovery::open`: `ct_eq` of the computed reply tag with the received one, tested once | the verdict | no (the result) |
| `client::Client::on_batch`: the search for a reply block by its identifier | the identifier, which the entry gateway sees | no |

A reply with bad padding returns before the tag check. The client drops both kinds of reply alike and sends nothing in answer to either.

## Data-independent timing

Arm guarantees data-independent timing for the instructions it lists only while `PSTATE.DIT` is set. The public functions of `Tunnel` in `anon-rpc-nym` and of `Client` and `Tunnel` in `anon-rpc-nox` that do secret work hold the guard. Each poll of a native driver holds it too, and so does its teardown. No guard is held across an `await`.

Built with the `sim` feature, both clients assert that the guard holds wherever they seal, open or derive a key. With the guards of either core removed, its simulator fails on every seed.

## Timing test

The examples `nym_dudect` and `nox_dudect` use the harness of the Tor client's test, which [Timing test](tor-constant-time-review.md#timing-test) describes. Each check times the operation for two classes of input and gives the largest Welch t of the raw and cropped times. A planted early-exit comparison of 32 octets must show a leak, or the check doesn't vouch for the code. The threshold is 4.5.

To run every check with 1,000,000 samples per run, run the following commands:

```sh
cargo run --release -p anon-rpc-nym --example nym_dudect
cargo run --release -p anon-rpc-nox --features node --example nox_dudect
```

On an Apple M5 Max, every Nym check passes with seeds 1, 2 and 3. The table gives the largest |t| for each seed in that order:

| Check | Planted | Real |
| --- | --- | --- |
| `nym-header-secret` | 9.77, 9.57, 12.86 | 1.90, 1.77, 0.47 |
| `nym-seal-seeds` | 8.29, 7.35, 7.62 | 1.67, 1.78, 2.79 |
| `nym-seal-plaintext` | 7.41, 6.19, 6.08 | 1.94, 1.43, 2.18 |
| `nym-lioness-encrypt-key` | 146.93, 144.69, 142.59 | 1.71, 2.17, 1.41 |
| `nym-lioness-decrypt-key` | 364.74, 386.83, 351.51 | 2.13, 1.43, 2.00 |
| `nym-lioness-decrypt-block` | 413.07, 400.01, 406.99 | 2.12, 1.42, 1.87 |
| `nym-ack-key` | 2018.10, 2097.73, 2111.44 | 1.59, 1.34, 1.52 |

A Nox packet or reply takes 200 to 230 microseconds, so one planted comparison is hard to see in it. Every Nox check except `nox-lioness-key` plants 32 of them. The results on the same machine are:

| Check | Seeds | Comparisons planted | Planted | Real |
| --- | --- | --- | --- | --- |
| `nox-packet-secret` | 11 | 32 | 1244.18 | 1.03 |
| `nox-packet-plaintext` | 1, 2 | 1 | 7.73, 5.11 | 1.27, 1.15 |
| `nox-block-secret` | 1, 2 | 1 | 7.81, 7.53 | 0.70, 2.74 |
| `nox-lioness-key` | 1, 2 | 1 | 159.99, 159.04 | 0.55, 1.22 |
| `nox-reply-plaintext` | 11 | 32 | 28.76 | 1.31 |
| `nox-reply-tag` | 11, 12, 13 | 32 | 53.64, 25.43, 219.79 | 1.34, 1.26, 2.40 |

Two earlier runs of `nox-reply-tag`, at load averages from 10 to 16, gave 19.08 and 20.39 for the real code, while the single planted comparison gave 2.69 and 3.30. The runs in the table were made at load averages from 2.6 to 4.0. The review found no branch on the tag before the verdict, and the cause of the two high readings isn't known.

Neither client has had the taint run that the Tor client had.
