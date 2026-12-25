# Constant-time review of the Tor client

This review covers every operation of `anon-rpc-tor` on a secret: the ntor and ntor v3 client handshakes and CREATE_FAST in `handshake.rs`, tor1 relay crypto in `crypt.rs`, and Counter Galois Onion (CGO) relay crypto in `cgo.rs`. The operations also include the onion-service code in `onion/ntor.rs`, `onion/crypt.rs`, `onion/keys.rs` and `onion/desc.rs`. For each branch, loop bound, early return and table lookup on those paths, the review gives the data that decides it and whether that data is secret. It then records three checks of the compiled code: a dudect timing test of every operation, a taint run of the handshakes, and a reading of the compiled comparisons.

The first-party libraries supply the primitives, and each library's constant-time review covers them: X25519 and the Ed25519 point arithmetic (`ecc`), HMAC-SHA-256 (`sha2`), SHA3-256 and SHAKE256 (`keccak`), AES (`aead`), and `ct-choice`. The SHA-1 library has no review. Its compression combines 32-bit words with additions, rotations and bitwise operations, or runs the FEAT_SHA1 instructions, and reads no table. Its loops count the blocks of the message, so their bounds depend on its length alone. The timing tests of tor1 relay crypto run it on secret data.

Secret data is:

- The client's ephemeral X25519 keys, the shared secrets, and every key seed and `verify` value.
- The MAC that the client computes before it compares it, and every key that a handshake derives.
- The CREATE_FAST value `X` and the KDF-TOR output, including `KH` before the comparison.
- The tor1 and onion-service hop keys, digest seeds and running digests, the AES keystream, the plaintext of every relay cell, and the SENDME tags.
- The CGO hop keys, each direction's tag and nonce, the POLYVAL hashes and the AES and counter-mode outputs.
- The INTRODUCE1 encryption and MAC keys and the INTRODUCE1 plaintext.

Public data is every relay identity and onion key, which hops use CGO, and the onion address with every key derived from it and the time period. Those keys are the blinded key, the subcredential and the descriptor keys. The onionskins and replies on the wire, every length, and the hop count are public too. So is the hop that a cell came from, and whether a handshake or a cell check succeeded.

The code follows one rule: control flow and memory addresses depend only on public data. Secrets flow only through the libraries, through copies of fixed or public length, and through `ct-choice` equality, whose result is the verdict.

## Handshakes (`handshake.rs`)

The handshake code has these branches and loops:

| Item | Decided by | Secret? |
| --- | --- | --- |
| `NtorClient::finish`, `Ntor3Client::finish`, `FastClient::finish`: reading the reply with `Reader::array` | the reply's length | no |
| `NtorClient::finish`, `Ntor3Client::finish`: `ct_eq` of the computed MAC with the relay's `AUTH`, ANDed with `is_contributory` of both shared secrets and tested once | the verdict, on which the client refuses the handshake | no (the result) |
| `FastClient::finish`: `ct_eq` of the computed `KH` with the relay's | the verdict; the keys are copied out before the test, so both paths do the same work up to the return | no (the result) |
| `hkdf_expand_sha256`, `kdf_tor`: the output bound, the block loop and the length of the last block | the output length | no |
| `Ntor3Client::start`, `Ntor3Client::finish`: the message bound, and the copy and decryption of the message | the message's length | no |
| `message_kdf`, `sha3_tweaked`, `sha3_tweaked_with`, `encap_len` | the lengths of the parts | no |
| The `Drop` wipes of the client secrets | none | n/a |

## Relay crypto (`crypt.rs`, `onion/crypt.rs`)

The tor1 layers and the onion-service hop share one structure. Tor1 uses AES-128 and SHA-1, and the hop uses AES-256 and SHA3-256:

| Item | Decided by | Secret? |
| --- | --- | --- |
| `Direction::set_digest`: the zeroed fields and the copied digest | fixed offsets | no |
| `Direction::recognize`: the early return when the `recognized` field isn't zero | the decrypted `recognized` field | no (see the next paragraph) |
| `Direction::recognize`: `ct_eq` of the four digest octets, tested once | the verdict | no (the result) |
| `ClientCrypt::encrypt`: the layer loop | the hop index | no |
| `ClientCrypt::decrypt`: the layer loop and the return at the first hop that recognizes the cell | the hop that sent the cell | no (the result) |
| `Ctr::apply`: the cached keystream, the whole batches and the tail | the data length | no |
| `Sha1::update`, `Sha1::finalize`: the block buffer and the padding | the message length | no |

The `recognized` field is zero in the plaintext of the hop that sent the cell. The client acts on that hop next, so the early return reveals nothing that the client's next action doesn't. At a layer that didn't send the cell, the field holds two octets of the later layers' keystream, because the plaintext field is zero. The early return then reveals whether those two keystream octets are zero, which says nothing about the keys or the plaintext. Arti makes the same early test.

## Onion service (`onion/ntor.rs`, `onion/keys.rs`, `onion/desc.rs`)

The onion-service client adds these items:

| Item | Decided by | Secret? |
| --- | --- | --- |
| `HsNtorClient::encrypt`: the copies and the encryption | the plaintext and header lengths | no |
| `HsNtorSent::finish`: reading the reply | the reply's length | no |
| `HsNtorSent::finish`: `ct_eq` of the computed MAC with the service's, ANDed with `is_contributory` of both shared secrets and tested once | the verdict | no (the result) |
| `hs_mac`, `mac_over` | the lengths of the parts | no |
| `blind`: `EdwardsPoint::decompress` refusing the identity | the onion address's key | no |
| `blind`: the clamp, the reduction and `EdwardsPoint::mul` | the address's key and the time period | no |
| `Layer::decrypt` in `desc.rs`: `ct_eq` of the descriptor MAC | the verdict, over keys derived from the address and the descriptor | no |

Anyone who knows the onion address can compute every input of key blinding and descriptor decryption, so neither operation reads a secret. The timing test still runs key blinding.

The authenticated SENDME check in `congestion/sendme.rs` tests the lengths of the expected tag and the received one. It then compares them with `ct_eq` and tests the result once. The other `==` and `!=` tests in the crate compare public keys, key types and keywords.

CGO (proposal 359) has no data-dependent branch below the verdict:

| Item | Decided by | Secret? |
| --- | --- | --- |
| `Uiv::decrypt`, `Uiv::encrypt`, `Et::apply`, `Prf::xor_payload`: the tweak hash, the block cipher and the keystream | fixed lengths: a 16-octet block, a 493-octet payload and a 512-octet tweak | no |
| `Uiv::update`: the key update | fixed lengths | no |
| `CgoLayer::decrypt_inbound`: `ct_eq` of the decrypted first block with the nonce, tested once, and the return | the verdict | no (the result) |
| `ClientCrypt::encrypt`, `ClientCrypt::decrypt`: whether a hop is CGO or tor1 | the circuit's handshakes | no |
| `Aes128Dec::decrypt`: the Armv8 or AES-NI rounds | the round count | no |
| `Polyval::hash` on PMULL: the groups of four blocks and the rest | the block count | no |

The CGO checks below time a whole three-hop stack of CGO layers, as the tor1 checks do.

## Timing test

The `tor_dudect` example in `crates/anon-rpc-tor/examples` runs the dudect method of Reparaz, Balasch and Verbauwhede (2017), as the libraries' timing tests do. Each check times one operation on inputs of two classes. Each sample draws its class and an input at random from a pool of 64 inputs per class, and copies the input to one place before the clock starts, so the timed span holds the operation and nothing else. The example runs Welch's t-test on the two timing distributions, raw and cropped at the fiftieth, seventy-fifth, ninetieth and ninety-ninth percentiles, and takes the largest |t|. A |t| over 4.5 is evidence that the classes take different times. A tor1 or onion-service hop sample runs its operation 16 times, and 64 times in the digest checks, so that one sample spans many ticks of the timer.

Each check runs twice. The first run times a planted variant: the real operation followed by an early-exit comparison of up to 32 octets that the real code must not make.

- When the classes differ in a secret, the planted variant compares the secret result with the fixed class's result. The result is the derived keys, the ciphertext, the plaintext or the SENDME tag.
- When the classes differ in where a MAC or digest is wrong, the planted variant compares the expected value with the received one, as code that used `==` does.
- When the classes differ in where a CGO cell changed, the planted variant compares the arriving cell's first 32 octets with the relay's. A comparison after decryption would exit at the same place in both classes, because the wide-block cipher turns any change into a new random block.

The planted run must show a leak, or the check can't vouch for the real code and the example exits with status 2. The second run times the real operation, and the example exits with status 1 if it shows a leak.

The checks and their classes are:

| Check | Operation timed | Classes |
| --- | --- | --- |
| `ntor-secret` | `NtorClient::start` and `finish` on a valid reply | a fixed secret against random ones |
| `ntor-auth` | the same, refused | `AUTH` wrong in octet 0 against octet 31 |
| `ntor3-secret` | `Ntor3Client::start` and `finish` on a valid reply, and the key squeeze | a fixed secret against random ones |
| `ntor3-auth` | the same, refused | `AUTH` wrong in octet 0 against octet 31 |
| `fast-secret` | `FastClient::start` and `finish` on a valid reply | a fixed `X` against random ones |
| `fast-auth` | the same, refused | `KH` wrong in octet 0 against octet 19 |
| `tor1-send-keys`, `tor1-send-plaintext` | three `Tor1Layer` key setups and `ClientCrypt::encrypt` to the third hop | fixed keys or plaintext against random ones |
| `tor1-receive-keys`, `tor1-receive-plaintext` | three key setups and `ClientCrypt::decrypt` of a cell from the third hop | fixed keys or plaintext against random ones |
| `tor1-receive-digest` | the same, refused | digest wrong in octet 0 against octet 3 |
| `cgo-send-keys`, `cgo-send-plaintext` | three `CgoLayer` key setups and `ClientCrypt::encrypt` to the third hop | fixed keys or plaintext against random ones |
| `cgo-receive-keys`, `cgo-receive-plaintext` | three key setups and `ClientCrypt::decrypt` of a cell from the third hop | fixed keys or plaintext against random ones |
| `cgo-receive-tampered` | the same, refused | the cell changed in octet 0 against octet 31 |
| `hs-introduce` | `HsNtorClient::start` and `encrypt` of an INTRODUCE1 body | a fixed secret against random ones |
| `hs-ntor-secret` | `HsNtorClient::start`, `encrypt` of an empty INTRODUCE1 body, and `HsNtorSent::finish` on a valid reply, and the key squeeze | a fixed secret against random ones |
| `hs-ntor-auth` | the same, refused | the MAC wrong in octet 0 against octet 31 |
| `hs-blind` | `blind` | a fixed identity against random ones |
| `hs-hop-send-keys` | `HsLayer::new` and `originate` | fixed keys against random ones |
| `hs-hop-receive-keys`, `hs-hop-receive-plaintext` | `HsLayer::new` and `decrypt` of a valid cell | fixed keys or plaintext against random ones |
| `hs-hop-receive-digest` | the same, refused | digest wrong in octet 0 against octet 3 |

The example computes each valid reply with a relay or service half of its own. It makes each valid cell by running the relay's side of the layers. Before it times anything, it checks that the client accepts every valid input and refuses every changed one. It builds with the workspace's release profile, the profile that the `anon-rpc` release builds use.

To run every check with the default 5,000,000 samples per run, run the following command:

```sh
cargo run --release -p anon-rpc-tor --example tor_dudect
```

To run only the checks whose names contain `FILTER`, with `SAMPLES` samples per run and seed `SEED`, run the following command:

```sh
cargo run --release -p anon-rpc-tor --example tor_dudect -- SAMPLES FILTER SEED
```

Each check draws its inputs from the seed and its own name, so a filtered run repeats the inputs of a full run with the same seed.

### Results

The example ran on 2026-12-19 on an Apple M5 Max (aarch64-apple-darwin) with rustc 1.99.1, 1,000,000 samples per run. It ran once with each of the seeds 8390050187278902373 (the default), 1 and 2, the three runs side by side. Other builds shared the machine, and the one-minute load average stayed between 9.6 and 28.9 across the runs. Each cell gives the three seeds in that order.

| Check | Planted \|t\| | Real \|t\| | Verdict |
| --- | --- | --- | --- |
| `ntor-secret` | 11.52 / 26.53 / 23.89 | 1.00 / 1.01 / 1.34 | pass |
| `ntor-auth` | 16.78 / 16.75 / 18.49 | 1.41 / 1.62 / 1.90 | pass |
| `ntor3-secret` | 19.70 / 22.80 / 19.91 | 1.39 / 0.80 / 1.40 | pass |
| `ntor3-auth` | 21.60 / 23.01 / 21.91 | 1.34 / 2.27 / 2.22 | pass |
| `fast-secret` | 156.95 / 156.69 / 159.78 | 1.63 / 0.56 / 1.92 | pass |
| `fast-auth` | 97.72 / 100.90 / 95.19 | 0.74 / 1.26 / 1.48 | pass |
| `tor1-send-keys` | 68.24 / 162.46 / 179.25 | 0.77 / 1.33 / 2.66 | pass |
| `tor1-send-plaintext` | 64.84 / 78.66 / 89.30 | 1.16 / 0.58 / 0.59 | pass |
| `tor1-receive-keys` | 61.23 / 91.08 / 57.50 | 1.04 / 0.99 / 1.82 | pass |
| `tor1-receive-plaintext` | 145.04 / 143.41 / 147.19 | 2.09 / 2.03 / 1.80 | pass |
| `tor1-receive-digest` | 12.74 / 12.30 / 12.28 | 2.98 / 1.76 / 2.01 | pass |
| `hs-introduce` | 29.80 / 27.63 / 25.86 | 2.01 / 1.23 / 1.83 | pass |
| `hs-blind` | 5.41 / 16.96 / 17.85 | 0.45 / 1.84 / 1.67 | pass |
| `hs-hop-send-keys` | 361.27 / 415.10 / 432.55 | 2.00 / 1.49 / 2.23 | pass |
| `hs-hop-receive-keys` | 185.15 / 222.37 / 197.58 | 1.25 / 2.61 / 1.58 | pass |
| `hs-hop-receive-plaintext` | 471.97 / 499.74 / 416.42 | 0.47 / 0.85 / 2.51 | pass |
| `hs-hop-receive-digest` | 36.13 / 64.16 / 43.95 | 1.54 / 0.74 / 0.68 | pass |

The two `hs-ntor` checks also time `encrypt`, because `finish` is a method of `HsNtorSent`, which only `encrypt` returns. They ran separately, with the default seed and 1,000,000 samples, at a one-minute load average near 7:

| Check | Planted \|t\| | Real \|t\| | Verdict |
| --- | --- | --- | --- |
| `hs-ntor-secret` | 3.25 | 2.45 | inconclusive |
| `hs-ntor-auth` | 4.90 | 0.87 | pass |

The real code showed no leak, but the planted leak of `hs-ntor-secret` stayed under the threshold, so that check doesn't vouch for the code.

The CGO checks ran on 2026-12-23 on the same machine with 1,000,000 samples per run and the same three seeds, at a one-minute load average between 8 and 29:

| Check | Planted \|t\| | Real \|t\| | Verdict |
| --- | --- | --- | --- |
| `cgo-send-keys` | 797.06 / 974.00 / 873.24 | 1.69 / 2.25 / 4.81 | pass on rerun |
| `cgo-send-plaintext` | 962.90 / 410.18 / 1025.69 | 0.92 / 1.19 / 1.41 | pass |
| `cgo-receive-keys` | 141.06 / 266.20 / 573.84 | 2.08 / 1.16 / 2.50 | pass |
| `cgo-receive-plaintext` | 232.36 / 693.09 / 476.50 | 0.77 / 0.74 / 0.82 | pass |
| `cgo-receive-tampered` | 971.95 / 709.08 / 935.44 | 1.27 / 1.45 / 1.69 | pass |

`cgo-send-keys` with seed 2 showed 4.81 at a load near 29. A rerun with the same seed at a load near 9 gave planted 756.17 and real 2.26.

In these runs of 1,000,000 samples, no real operation showed a leak on its last run. Every planted variant did except that of `hs-ntor-secret`. The next weakest planted signals, 4.90 from `hs-ntor-auth` and 5.41 from `hs-blind` with the default seed, sit near the threshold, so a run with fewer samples can leave those checks without a vouched result.

### Repeated inputs in relay crypto

A later run on 2026-12-24 did show a difference in four relay checks. With 1,000,000 samples and the default seed, `tor1-send-keys` gave 10.20, `tor1-send-plaintext` 7.06, `tor1-receive-keys` 4.99 and `hs-hop-receive-plaintext` 4.74. A scratch copy of the example then ran those checks on the same machine with 5,000,000 samples per run, in four settings that took turns:

- **Fixed against varied:** the check as it stands. One class repeats one input, and the other draws from 64 inputs.
- **Varied against varied:** both classes draw from the same 64 inputs.
- **Fixed against fixed:** each class repeats one input, and the two inputs differ.
- **Fixed against varied, DIT on:** the check as it stands, with `PSTATE.DIT` set.

Each cell gives the real \|t\| for seeds 44, 55 and 66. `tor1-send-keys` also ran with seeds 77, 88 and 99.

| Check | Fixed against varied | Varied against varied | Fixed against fixed | Fixed against varied, DIT on |
| --- | --- | --- | --- | --- |
| `tor1-send-keys` | 6.11 / 5.30 / 11.31 / 2.12 / 6.75 / 1.25 | 1.49 / 1.02 / 0.48 / 2.18 / 0.93 / 1.84 | 0.97 / 1.00 / 1.24 / 0.94 / 1.80 / 1.41 | 0.88 / 0.67 / 0.96 / 1.47 / 1.57 / 2.25 |
| `tor1-send-plaintext` | 6.07 / 4.83 / 5.90 | 2.03 / 1.49 / 1.54 | not run | 2.18 / 2.00 / 0.77 |
| `tor1-receive-keys` | 14.81 / 3.36 / 5.40 | 1.66 / 2.02 / 1.45 | not run | 1.32 / 1.11 / 2.98 |
| `hs-hop-receive-plaintext` | 4.54 / 4.24 / 0.94 | 0.64 / 1.36 / 1.38 | not run | 1.81 / 1.28 / 0.82 |

With DIT off, the relay code takes a slightly different time when the same input comes back than when inputs vary. Two different keys that each repeat take the same time, so these runs show no dependence on the value of a key. The difference is gone with DIT on, which points to the processor and not to a branch or a table lookup in the code. The runs don't identify which part of the processor causes it. The other checks ran only with 1,000,000 samples, so they can't exclude a difference this small.

On 2026-12-24 the four checks ran again with the client's guards, 5,000,000 samples and seeds 44, 55 and 66. The one-minute load average stayed between 6 and 19. Each check holds a guard, as the client does:

| Check | Seed 44 | Seed 55 | Seed 66 |
| --- | --- | --- | --- |
| `tor1-send-keys` | 0.99 | 4.47 | 1.38 |
| `tor1-send-plaintext` | 1.95 | 1.41 | 2.83 |
| `tor1-receive-keys` | 2.14 | 1.69 | 1.59 |
| `hs-hop-receive-plaintext` | 1.14 | 2.62 | 2.50 |

`tor1-send-keys` then ran with seeds 55, 77, 88 and 99 and gave 4.84, 0.75, 0.73 and 0.34. The two results of seed 55 have opposite signs. Every planted variant showed its leak.

These runs came from one build with the timing programs of `aead-ciphers` and `sha2-hmac`, and the features those programs enable made each measurement about 25% slower. Built on its own, as the run command in "Timing test" builds it, `tor1-send-keys` with seed 55 gave 1.36 and 0.97 in two runs.

## Taint run

The SDK's `tools/ct-taint` runs aarch64 code in an emulator that tracks secret data byte by byte. It reports every branch, memory address, division and non-DIT instruction that a secret reaches. It also reports every DIT-listed instruction that a secret reaches while `PSTATE.DIT` is 0. This repository doesn't include ct-taint. The run for this review used the tool at SDK commit `7e56bd5752`, with entries for these operations added to its driver. A library outside this repository calls the crate from those entries and builds with the workspace's release profile. In each entry the client's ephemeral secret is the secret, or for the onion-service hop its 148 octets of key material. A prepare function computes the reply of the relay or the service, and the emulator runs it with nothing secret before the entry.

With seeds `0xc77a17` and `1`, ct-taint reported these findings:

| Entry | Operation | Findings with DIT on | Findings with DIT off |
| --- | --- | --- | --- |
| `tor_ntor` | `NtorClient::start` and `finish` on a valid reply | one branch, the test of the verdict | the same branch, and secret data through DIT-listed instructions of HMAC-SHA-256 |
| `tor_ntor3` | `Ntor3Client::start` and `finish` on a valid reply, and the key squeeze | one branch, the test of the verdict | the same branch, and secret data through DIT-listed instructions of SHA-3 and AES |
| `tor_hs_ntor` | `HsNtorClient::start` and `HsNtorSent::finish` on a valid reply, and the key squeeze | one branch, the test of the verdict | the same branch, and secret data through DIT-listed instructions of SHA-3 |
| `tor_hs_introduce` | `HsNtorClient::start` and `encrypt` | none | secret data through DIT-listed instructions of SHA-3 and AES |
| `tor_hs_hop` | `HsLayer::new`, `decrypt` of a valid cell, and `originate` | two branches, the tests of `recognized` and of the digest verdict | the same branches, and secret data through DIT-listed instructions of SHA-3 and AES |

Every emulated run gave the outputs of a native call on the same inputs, and no run executed an instruction form outside the tool's differential test. Each branch decides on a result that the review tables mark as public. A planted copy of `tor_ntor`, `tor_ntor3`, `tor_hs_ntor` and `tor_hs_hop` adds an early-exit comparison of 32 secret octets. In each copy, ct-taint reported the branch of that comparison as well as the real code's.

The emulator doesn't decode the FEAT_SHA1 instructions, so the timing test alone covers tor1 relay crypto and CREATE_FAST.

## Compiled comparisons

In the release build of the `tor_dudect` example, every `ct_eq` on a MAC, `KH` or digest compiles to a call of the slice comparison in `ct-choice`. That function branches only to test the two lengths, which are public, and to count its loop. It turns the ORed differences into a mask with `CSETM`. Each handshake then ANDs that mask with the masks from `is_contributory`, and the relay crypto takes the digest mask alone. In both, the code tests the result once.

## Data-independent timing

Arm guarantees data-independent timing for the instructions it lists only while `PSTATE.DIT` is set. Where the processor has it, the client sets it for all its secret work. That covers the relay cells, the Tor, onion-service and TLS handshakes, the TLS records, and the hashing, MACs, key derivation, comparisons and wipes inside them. The guard in `ecc-field` sets the bit and restores the caller's value when it drops. A guard inside another doesn't write the bit, because the write serializes the core.

The guards sit on entry points, not on a thread:

- `Client::new` and `Client::handle` of `anon-rpc-tor` hold one for each call, so work that a caller runs on its own thread is covered too.
- The native driver holds one for each poll of its future and for its teardown, so the calls of `handle` inside a poll don't write the bit again.
- `ClientCrypt::encrypt` and `decrypt`, the handshakes' public functions, `CgoLayer`, `CgoRelayLayer` and `HsLayer` hold one too. The known-answer tests, the sims and the timing example call them directly.
- In `tls-client`, `Client` and `LinkClient` hold one for construction, `input`, `read`, `write`, `export`, `release_buffers` and `close`. `tls-stream` holds one for each poll of a session.

No guard is held across an `await` or after a call returns, so the caller's mode comes back at every return.

The TLS 1.3 modules that the Lean extraction covers (`schedule`, `record`, `machine`, `handshake`, `connection`, `client` and the others) carry no guard of their own. In the library, only `Client` and `LinkClient` call them, under their guards. These modules are also public, and the fuzz targets, the benches and the tests of `tls-client` and `tls-client-floor` call them directly without a guard. The same holds for `Tor1Layer::new` and `ClientCrypt::push`, which the Lean extraction of `anon-rpc-tor` covers: `Client::handle` calls them under its guard, and a direct caller sets none.

Built with the `sim` feature, the Tor client asserts that DIT holds wherever a cell layer, a CGO layer, or a handshake's MAC, KDF or hash runs. On a processor without DIT the assertion passes. `tls-client` asserts it in its TLS 1.2 record and handshake code, in its first message for both versions and in the link handshake. With the guards made to do nothing, the tests of both crates fail 15 of these assertions.

On an Apple M5 Max, an outermost guard costs about 90 cycles for its two writes and a nested one about 3. One cell through three tor1 hops took 4,846 instructions and 1,348 cycles when its own guard wrote the bit. Under a guard that the driver already held, it took 4,842 instructions and 1,212 cycles. Before the change it took 4,833 instructions and 1,235 cycles. The difference under a held guard is within the noise of these runs, which ran at a load average near 10.

The timing tests run in the mode the client runs in, with a guard held around each check.

The browser worker runs the Tor client compiled to WebAssembly. Browsers don't expose `PSTATE.DIT`, so the guard does nothing there and the browser worker isn't covered.

