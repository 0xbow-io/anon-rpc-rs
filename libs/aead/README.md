# aead

Authenticated encryption with associated data in three `no_std` crates, whose only dependencies are the ct library's `ct-choice` and `ct-wipe`:

- `chacha20-poly1305` (package `provisional-chacha20-poly1305`): ChaCha20-Poly1305 (`AEAD_CHACHA20_POLY1305`, RFC 8439) and XChaCha20-Poly1305 (draft-irtf-cfrg-xchacha-03), with ChaCha20 and Poly1305 on their own.
- `aes-gcm` (package `provisional-aes-gcm`): AES-128-GCM and AES-256-GCM (`AEAD_AES_128_GCM` and `AEAD_AES_256_GCM`, FIPS 197 and SP 800-38D) with a 96-bit nonce and a 128-bit tag, the AEADs of TLS 1.3. It also exposes AES counter mode, the AES-128 block cipher in both directions and POLYVAL (RFC 8452), which Tor's Counter Galois Onion relay encryption builds on.
- `aes-gcm-siv` (package `aes-gcm-siv-aead`): AES-256-GCM-SIV (`AEAD_AES_256_GCM_SIV`, RFC 8452), which Nym's packets use, with a 96-bit nonce and a 128-bit tag. It runs on the AES and POLYVAL of `aes-gcm`.

All three build on `aead-ciphers`, which holds the `Error` type they return, the constant-time tag compare and the buffers of the vector-returning forms. Each AEAD crate re-exports `Error` and `TAG_BYTES`, so a caller depends on the AEAD crate alone. The other public items of `aead-ciphers`, and each crate's `kat` module, exist for the AEAD crates and the test vectors and aren't a stable API.

This implementation is unaudited.

```rust
use aes_gcm::gcm::Aes128Gcm;

let cipher = Aes128Gcm::new(&[0x42; 16]);
let nonce = [0x24; 12];
let sealed = cipher.seal(&nonce, b"header", b"a record")?;
assert_eq!(cipher.open(&nonce, b"header", &sealed)?, b"a record");
# Ok::<(), aes_gcm::Error>(())
```

Each AEAD seals and opens in place over the caller's buffer with a detached 16-octet tag, and with the `alloc` feature also returns a new vector. Keys and every expanded key or Poly1305 state are wiped on drop.

With ChaCha20-Poly1305 and AES-GCM, never use a nonce twice with one key. XChaCha20-Poly1305's 192-bit nonce can be drawn at random. A Poly1305 key from `poly1305::mac` authenticates one message only, because two tags under one key give `r` away.

## Specifications

Each module follows these specifications:

| Module | Specification |
|---|---|
| `chacha20` | RFC 8439 sections 2.1 to 2.4; `HChaCha20` from draft-irtf-cfrg-xchacha-03 section 2.2 |
| `poly1305` | RFC 8439 section 2.5. `Limbs64` uses the radix-`2^64` layout of OpenSSL's 64-bit `poly1305_blocks`, and `Limbs26` the 32-bit layout of poly1305-donna. |
| `chacha20poly1305` | RFC 8439 sections 2.6 and 2.8; XChaCha20-Poly1305 from draft-irtf-cfrg-xchacha-03 section 2.3 |
| `aes` | FIPS 197 sections 5.1 and 5.2; the S-box is the circuit of Boyar and Peralta, "A depth-16 circuit for the AES S-box" (2012) |
| `ghash` | SP 800-38D sections 6.3 and 6.4 |
| `gcm` | SP 800-38D sections 6.2, 6.5, 7.1 and 7.2, as RFC 5116 section 5 uses them |
| `block` | FIPS 197 sections 5.1 to 5.3; the inverse S-box is the forward circuit between two inverse affine maps |
| `aes_gcm_siv` | RFC 8452 sections 4 and 5 for AES-256: the record keys of section 4, POLYVAL over the padded associated data, the padded plaintext and the length block, and the counter blocks of the tag with bit 7 of octet 15 set and a 32-bit little-endian counter that wraps |
| `polyval` | RFC 8452 section 3 and appendix A: `POLYVAL(H, X) = ByteReverse(GHASH(mulX_GHASH(ByteReverse(H)), ByteReverse(X)))` |

## Opening

Opening computes the tag over the ciphertext and associated data first and compares it with the given tag in constant time. Only a matching tag lets it decrypt. A bad tag returns `Error::Unauthentic` and zeroes the buffer, so a caller that ignores the error reads neither plaintext nor ciphertext as plaintext. The vector-returning `open` also returns `Error::Unauthentic` for input shorter than a tag. The incumbents leave the ciphertext in the buffer instead.

AES-256-GCM-SIV's tag covers the plaintext, so `open` decrypts first and compares the tag it computes over the result. On a bad tag it zeroes the buffer, which then holds plaintext, and returns `Error::Unauthentic`.

## Limits

Lengths past the standards' limits are typed errors:

| Limit | ChaCha20-Poly1305 | AES-GCM |
|---|---|---|
| Plaintext | `P_MAX = 274,877,906,880` octets (RFC 8439 section 2.8): keystream blocks 1 to `2^32 - 1` | `2^36 - 32` octets (SP 800-38D section 5.2.1.1), `Error::TooLong` |
| Associated data | `2^64 - 1` octets, more than any buffer | `2^61 - 1` octets, `Error::AadTooLong` |
| ChaCha20 keystream | The last block is number `2^32 - 1`; `apply_keystream` refuses a buffer past it with `Error::CounterExhausted` | n/a |

AES-256-GCM-SIV takes plaintexts and associated data of up to `P_MAX = A_MAX = 2^36` octets (RFC 8452 section 6), and returns `Error::TooLong` and `Error::AadTooLong` past them.

Two of the limits differ from what other implementations enforce:

- RFC 5116 sections 5.1 and 5.2 give `AEAD_AES_*_GCM` a `P_MAX` of `2^36 - 31` octets, one octet more than SP 800-38D's `2^39 - 256` bits. `aes-gcm` enforces GCM's bound.
- RustCrypto's `chacha20` 0.10.2 refuses keystream block `2^32 - 1`, so `chacha20poly1305` 0.11.0 refuses a plaintext of exactly `P_MAX` octets. RFC 8439 allows it, and so does `chacha20-poly1305`.

## Constant time

Every path runs in time that depends only on the lengths of its inputs, and reads no memory at an address that depends on a key, a nonce or a message. ChaCha20 is additions, XORs and rotations. On aarch64 it runs up to four blocks at once in NEON registers. On WebAssembly built with `+simd128` it runs each whole four-block run in 128-bit SIMD registers and fewer blocks on 32-bit words, because in V8 a lone block's rounds take longer in SIMD. Elsewhere, and for `HChaCha20` on aarch64, it runs on 32-bit words. Poly1305 reduces by carries and selects its final reduction by mask, with its accumulator in two 64-bit limbs on 64-bit targets and five 26-bit limbs elsewhere. The portable AES is bitsliced: four blocks in eight 64-bit words, with Boyar and Peralta's S-box circuit, so it has no table. The portable GHASH multiplies with integer multiplications of operands masked to every fourth bit, so it has no table either. Where the CPU has them, AES and GHASH run on the ARMv8 `AESE`, `AESMC` and `PMULL` instructions or on x86-64 AES-NI and `PCLMULQDQ`. On ARMv8, GCM encrypts eight counter blocks at a time and GHASH reduces once per eight blocks, through `H` to `H^8` computed with the key. With the `std` feature (on by default) the crate detects those at run time, so a build for iOS or Android, which doesn't enable them for the whole crate, still uses them.

The vector backends' sizes follow from the 32 vector registers of aarch64. NEON ChaCha20 interleaves at most four blocks, whose sixteen rows fill half the registers and leave room for the input rows and the rotation table. ARMv8 GCM encrypts eight counter blocks per pass, because eight states and fifteen round keys fit the registers. GHASH sums the products of eight blocks before one reduction, which is linear, so each block waits on a shorter chain of reductions. HChaCha20 runs on 32-bit words on every target, because on aarch64 and in V8 its single block leaves the vector code's longer latency nothing to overlap with.

The bitsliced AES puts the octet in row `r` and column `c` of block `k` (FIPS 197 section 3.4) at bit `16r + 4c + k` of each word, so `ShiftRows` rotates 16-bit fields and `MixColumns` reaches the next row by rotating the word by 16. GHASH holds a block as the big-endian integer of its octets, so coefficient `i` is bit `127 - i` and multiplying by `x` shifts right by one. `Limbs64` keeps `h2` at most 4 between blocks and below 8 within one, and `s1 = r1 + r1 / 4` is exactly `5 r1 / 4` because the clamp clears the two low bits of `r1`. With `r0` and `r1` below `2^60` and `s1` below `2^61`, each 128-bit sum stays below `2^127`.

The [constant-time review](https://0xbow-io.github.io/privacy-pools-sdk-rs-v2/libraries/aead/constant-time-review) lists every branch, loop bound and table lookup and the data that decides it. `scripts/ct_asm.sh` lists the conditional branches and selects that release builds emit for five targets, and `crates/aead-ciphers/examples/aead_ciphers_dudect.rs` times the secret paths with the dudect method, and `crates/aes-gcm-siv/examples/aes_gcm_siv_dudect.rs` those of AES-256-GCM-SIV: sealing under a zero and a random key and text, on both backends, and opening a tag wrong in its first or its last octet. It holds `PSTATE.DIT` where the processor has it, as the Tor and TLS clients do, and `-- 5000000 nodit` runs it without.

## Test vectors

`crates/aead-ciphers/tests/kat.rs` runs every vector of the Lean specification's files under `lean/vectors/` through the three ciphers' crates, 13,630 of them: the RFC 8439, RFC 8452, FIPS 197 and SP 800-38D texts with their intermediate values, the GCM paper, RFC 8448's TLS records, the vector files of ring, RustCrypto and Go, the boundary cases of `vectors/oracle`, and the refusals the texts require. Each successful authenticated decryption runs again with one tag bit flipped and must then fail. RustCrypto computes the oracle's lines, ring must agree on each ChaCha20-Poly1305 and AES-GCM line with a 12-octet nonce and a 16-octet tag, and `generate.py` checks the rest against Go, OpenSSL and its own Poly1305. To regenerate `oracle.txt`, run `cargo run --release --locked --manifest-path libs/aead/lean/vectors/oracle/Cargo.toml`, which writes into the directory given as its first argument, by default `libs/aead/lean/vectors`. The test composes the TLS 1.3 record functions of RFC 8446 sections 5.2 and 5.3 from the AEADs; the record layer belongs to the TLS library. It checks each file's count against the Lean runner's. AES runs bitsliced and on the AES instructions, Poly1305 in both accumulator widths, and ChaCha20 on its vector backend and on 32-bit words, and each must give the expected value.

GCM needs no AES inverse cipher, so `kat.rs` checks a vector of the inverse cipher through the forward cipher, because `INVCIPHER(K, C) = P` exactly when `CIPHER(K, P) = C`. Each state of an inverse-cipher trace is checked by finishing the forward cipher from it. The `aes-gcm` package's `block_kat` runs `block::Aes128Dec` itself on FIPS 197 C.1 and SP 800-38A F.1.1, and on 64 seeded keys against `Aes128Enc`. It runs POLYVAL on RFC 8452 appendix A, and on 1 to 7, 9 and 32 blocks against hashing one block at a time. It runs `hash_padded` on 0 to 3 lead blocks and 0 to 200 more octets against the blocks it pads them into. With the `kat` feature both run on the bitsliced backend too. `ctr_kat` checks that `restart` gives the keystream of a fresh counter.

```sh
cargo test -p aead-ciphers --test kat
```

`crates/aes-gcm-siv/tests/kat.rs` runs the 26 AES-256-GCM-SIV vectors of RFC 8452 appendices C.2 and C.3 through the detected backend and the portable one. Each vector must seal to its ciphertext and tag and open back, a flipped octet in any position must be refused, and a refused open must leave the buffer zero:

```sh
cargo test -p aes-gcm-siv-aead --test kat
```

On WebAssembly, the test checks the files one after another, because WASI has no threads. To check the SIMD backend, build the test for `wasm32-wasip1` with `CARGO_ENCODED_RUSTFLAGS=-Ctarget-feature=+simd128` and run it under a WASI runtime with the library directory preopened.

## Differences from the incumbents

The differential fuzz target in `fuzz/` compares `chacha20-poly1305` and `aes-gcm` with the RustCrypto releases they replace: `chacha20poly1305` 0.11.0, RustCrypto's `aes-gcm` 0.11.1, `chacha20` 0.10.2 for the ChaCha20 and XChaCha20 keystreams and HChaCha20, and `poly1305` 0.9.1. Each input seals one message with every AEAD, then opens the seal after flipping a bit of the ciphertext, tag, associated data, nonce or key, or dropping the last ciphertext octet. Every implementation must give the same ciphertext, tag, verdict and plaintext. An input holds up to 64 octets of associated data, four GHASH blocks, so every padding length runs. Its message holds up to 16,385 octets, so GCM's one-pass ARMv8 kernel, which runs from 512 octets, runs on messages of every length up to a 16 KiB record and one octet past it. Half the replay's inputs, and the short seeds, keep the message to 340 octets: five ChaCha20 blocks and part of a sixth, so a counter up to seven blocks from the end of its range runs into it, and 21 AES blocks, so the four-block CTR batches and their tail both run. A keystream canary arms only from 16 octets, because two shorter keystreams can agree by chance. GCM runs on the bitsliced AES and portable GHASH and on the detected instructions, and Poly1305 runs in both accumulator widths. ChaCha20's keystream runs on its vector backend and on 32-bit words.

The target also compares AES-128 and AES-256 counter mode in `aes_gcm::ctr::Aes128Ctr` and `Aes256Ctr`, on the detected instructions and on the bitsliced AES, with `ctr` 0.10.1 over `aes` 0.9.4. Each runs in three calls, split at the length of the associated data and up to 32 octets after it, so a call can start inside a block. The initial counter block is 12 octets of the nonce and the shaped 32-bit counter, so the low word wraps within the message and carries into the nonce octets.

The outputs agree everywhere except the last keystream block. `chacha20-poly1305` produces a keystream that ends exactly at block `2^32 - 1`, which `chacha20` refuses. On a bad tag, both crates zero the buffer, which the target checks after every refused open.

The replay runs the target on 2,000 inputs generated from each of two seeds and on three messages of 16 KiB less one octet, 16 KiB and 16 KiB and one, twice per seed. The corpus holds seeds of those three lengths too, so libFuzzer's length bound reaches them. It requires the two runs to agree on every count, every planted bug to be caught, the last-block class and refused opens to be reached, and each seed's digest of the outputs to equal the committed one. The digest covers the first-party outputs only. Without the fuzz crate's `oracle` feature, the replay builds none of the four crates. It then checks each output against the other first-party outputs and the committed digest, and each canary against the first-party answer. Run both seeds from the repository root:

```sh
cargo run --release --locked --manifest-path libs/aead/fuzz/Cargo.toml --example replay --no-default-features -- --seed 1 --digest e7df716d2a96ba61
cargo run --release --locked --manifest-path libs/aead/fuzz/Cargo.toml --example replay --no-default-features -- --seed 2 --digest e28d4648493625ca
```

With the oracles, the same seeds must give the same digests:

```sh
cargo run --release --locked --manifest-path libs/aead/fuzz/Cargo.toml --example replay -- --seed 1 --digest e7df716d2a96ba61
cargo run --release --locked --manifest-path libs/aead/fuzz/Cargo.toml --example replay -- --seed 2 --digest e28d4648493625ca
```

`siv_replay` replays the `gcm-siv` target, which compares `Aes256GcmSiv` on both backends with RustCrypto's `aes-gcm-siv` 0.12.1: sealing, opening, opening a forged tag and the vector forms. Three planted bugs must be caught: a nonce left out of the record keys, associated data left out of the tag and a dropped partial block.

```sh
cargo run --release --locked --manifest-path libs/aead/fuzz/Cargo.toml --example siv_replay -- --seed 1 --digest 62db2b6129d3df6b
cargo run --release --locked --manifest-path libs/aead/fuzz/Cargo.toml --example siv_replay -- --seed 2 --digest 09c40e12a996e815
```

## Proofs

The Lean specification is under `lean/`. The Rust is written so that Charon and Aeneas can extract it: loops are `while` loops with their bounds named, and the portable code has no trait objects. Aeneas also can't extract a closure that takes a mutable borrow, a store through a borrow of an array element in a loop, a loop that writes through a `&mut` parameter, or a tuple bound from a `match`, and it reads a local named like a module (`aes`) as that module. So the vector forms split around the in-place call, loops write to a local array, and each `match` arm finishes its own work.

Each crate's `lean/check.sh` extracts it to Lean with Charon and Aeneas, checks that the committed extraction matches the source, and compiles it with the proofs against the specification in `lean/`. `crates/chacha20-poly1305/lean/check.sh` extracts ChaCha20, Poly1305 in both accumulator widths, ChaCha20-Poly1305 and XChaCha20-Poly1305 with the aarch64 NEON backend, and `crates/aes-gcm/lean/check.sh` extracts bitsliced AES, GHASH, AES-GCM, AES counter mode, the AES-128 block cipher in both directions and POLYVAL with the aarch64 AES and PMULL backends. `crates/aead-ciphers/lean/check.sh` extracts the error, the tag compare and the vector forms' buffers, and holds the models of the loads and stores both aarch64 backends run; the other two packages take those names from its extraction. `aead-ciphers` has no target `#[cfg]`, and its one target-dependent call, ct-choice's barrier, is the identity in every form, so its theorems hold on every target. Each intrinsic the aarch64 backends call is defined as its model in the repository's `lean/arm-a64`. The AES-NI and PCLMULQDQ backends' intrinsics are the models in `lean/x86-64`. The examples `aes_gcm_arm_kat` and `aes_gcm_x86_kat` of `aes-gcm` and `chacha20_poly1305_arm_kat` and `chacha20_poly1305_wasm_kat` of `chacha20-poly1305` run each intrinsic their backends call over a fixed xorshift64 stream of operands and print the results, which the runners of `lean/arm-a64`, `lean/x86-64` and `lean/wasm-simd128` compare with the models. Among them, `chacha20_poly1305_arm_kat` checks the TBL and 16-bit REV32 models of `lean/arm-a64` on the CPU. `lean/x86-64/kat.sh` and `lean/wasm-simd128/kat.sh` build and run theirs. The `--cfg chacha20_poly1305_extraction` build compiles the portable ChaCha20 keystream and both Poly1305 widths beside the aarch64 code, so one extraction holds every backend. Each AEAD crate has a second extraction, for x86_64, that holds the same public functions with AES-GCM on the AES-NI and PCLMULQDQ backends and ChaCha20 on the portable keystream, and a third, for wasm32 with `+simd128`, that holds them with the SIMD keystream, Poly1305 on the five-limb accumulator, and AES-GCM on the portable backend, the only one there. `crates/aes-gcm-siv/lean/check.sh` extracts AES-256-GCM-SIV for the host, x86_64, wasm32, armv7, i686 and aarch64 Android, and takes the block cipher, counter mode and POLYVAL from the extraction of `aes-gcm` for the same target. Each also has extractions for armv7 and i686 Android (`armv7-linux-androideabi`, `i686-linux-android`), which hold the public functions on the portable backends, and `aes-gcm` has one of counter mode and the block cipher for aarch64 Android, which doesn't enable `aes`, so `new` picks the AES instructions or the bitsliced engine at run time. Elsewhere in `aes-gcm`, a target feature changes only the bodies of the `available()` checks, which every extraction leaves opaque, so AES-GCM, GHASH and POLYVAL on aarch64 Android are the host extraction's code and its theorems hold for either answer. In each, the names of the functions that don't depend on the target resolve to the host extraction's. The simd128 intrinsics are the models in `lean/wasm-simd128`.

The proofs in `crates/chacha20-poly1305/lean/Chacha20Poly1305/Proofs/`, `crates/aes-gcm/lean/AesGcm/Proofs/`, `crates/aes-gcm-siv/lean/AesGcmSiv/Proofs/` and `crates/aead-ciphers/lean/AeadCiphers/Proofs/` use only Lean's three standard axioms, which the check's audit confirms:

- `Poly1305.mac_spec`: `poly1305::mac` returns `Aead.Spec.Poly1305.mac` for every key and message, through `Limbs64`.
- `Limbs64.block_spec`: a block keeps `h2` at most 4, so the `h2 <= H2_MAX` assertion in `block` holds on every call, and returns `(h + n) r` modulo `2^130 - 5`.
- `Limbs26.new_spec`, `Limbs26.block_spec` and `Limbs26.tag_spec`: the accumulator of 32-bit targets sets up the clamped `r`, returns `(h + n) r` modulo `2^130 - 5` from every block with each limb within its bound, so nothing wraps, and returns `(h + s) mod 2^128` as the tag.
- `ChaCha20.block_state_spec`: the scalar block function returns section 2.3's twenty rounds plus the input state.
- `Ct.tags_equal_spec`: `tags_equal` returns whether the first `len` octets of the two tags are equal.
- `Keystream.xor_keystream_portable_spec`: when the buffer fits in the blocks the 32-bit counter has left, the portable keystream XORs octet `k` of the buffer with octet `k mod 64` of block `counter + k / 64`.
- `Encrypt.encrypt_bytes`: with the key and nonce words that `KeyWords::new` and `nonce_words` return, that buffer is `Aead.Spec.ChaCha20.encrypt` of the input (RFC 8439 section 2.4.1).
- `Encrypt.hchacha20_spec`: `hchacha20` returns the words of `Aead.Spec.XChaCha20.hchacha20`, the subkey of draft-irtf-cfrg-xchacha-03 section 2.2.
- `Neon.neon_rounds_spec`: the NEON `rounds` leaves each interleaved block's four rows holding section 2.3's twenty rounds of that block's state, row `r` holding words `4 r` to `4 r + 3`.
- `Neon.xor_keystream_spec`: when the buffer fits in the blocks the 32-bit counter has left, `xor_keystream`, which runs the NEON keystream on aarch64, XORs the same keystream as the portable one.
- `Neon.first_half_block_spec`: `first_half_block` returns octets 0 to 31 of block `counter`, the one-time key of RFC 8439 section 2.6.
- `Neon.apply_keystream_spec`: `apply_keystream` returns `Aead.Spec.ChaCha20.encrypt` of the buffer, and `CounterExhausted` with the buffer unchanged where the spec has no encryption.
- `X86.xor_keystream_spec` and `X86.first_half_block_spec`: on x86_64, `xor_keystream` and `first_half_block` meet the same statements as on aarch64, through the portable keystream and `first_half_block_portable`.
- `Wasm32.simd_rounds_spec`: the simd128 `rounds` meets the statement of `Neon.neon_rounds_spec`.
- `Wasm32.xor_keystream_spec` and `Wasm32.first_half_block_spec`: on wasm32 with `+simd128`, `xor_keystream` and `first_half_block` meet the same statements as on aarch64. The keystream's proof takes `usize` to have 32 bits, as it has on wasm32.
- `Wasm32Mac.mac_spec` and `Wasm32Mac.tag_spec`: on wasm32, `poly1305::mac` and ChaCha20-Poly1305's `tag`, on the five-limb accumulator, meet the same statements as on 64-bit targets.
- `Aead.absorb_padded_spec`: `absorb_padded` runs section 2.5.1's steps over the data and its `pad16`.
- `Aead.tag_spec`: `tag` returns `Poly1305.mac` of section 2.8.1's `mac_data` under the one-time key.
- `Aead.seal_spec` and `Aead.open_spec`: `seal` and `open` are section 2.8's AEAD_CHACHA20_POLY1305 encryption and decryption. On a tag mismatch `open` returns `Unauthentic` and zeroes the buffer, and past `P_MAX` both return `TooLong` with the buffer untouched.
- `Aead.chacha_seal_spec` and `Aead.chacha_open_spec`: the detached methods of `ChaCha20Poly1305`, from `new(key)`, are the same functions of the key's octets.
- `Aead.xchacha_seal_spec` and `Aead.xchacha_open_spec`: the detached methods of `XChaCha20Poly1305`, from `new(key)`, are the XChaCha draft's AEAD_XChaCha20_Poly1305, through HChaCha20's subkey and the 12-octet nonce.
- `Aead.chacha_seal_vec_spec`, `Aead.chacha_open_vec_spec`, `Aead.xchacha_seal_vec_spec` and `Aead.xchacha_open_vec_spec`: the vector-returning `seal` returns the ciphertext followed by its tag for a plaintext at least 32 octets short of `usize::MAX`, and `open` takes the last 16 octets as the tag and returns the plaintext, or `Unauthentic` for fewer than 16 octets.
- `X86Aead` and `Wasm32Aead` hold the x86_64 and wasm32 forms of these theorems under the same names (`chacha_seal_spec` to `xchacha_open_vec_spec`), with `apply_keystream_spec`. The wasm32 ones take `usize` to have 32 bits.
- `GcmAead.aes128_seal`, `aes128_open`, `aes256_seal` and `aes256_open`: a cipher built with `new` seals and opens in place as SP 800-38D's authenticated encryption and decryption do under AES with that key, for every key, nonce, associated data and text, including the lengths GCM refuses. A text too long returns `TooLong` and associated data too long returns `AadTooLong`, both with the buffer untouched, and a bad tag returns `Unauthentic` with the buffer zeroed. The theorems hold for whichever of the portable and Armv8 backends `new` picks.
- `X86.aes128_seal`, `aes128_open`, `aes256_seal` and `aes256_open`: the same on x86_64, for the portable, AES-NI and PCLMULQDQ backends.
- `Wasm32Gcm.aes128_seal`, `aes128_open`, `aes256_seal` and `aes256_open`: the same on wasm32, whose only backend is the portable one.
- `aes128_seal_vec`, `aes128_open_vec`, `aes256_seal_vec` and `aes256_open_vec`, in each of `GcmAead`, `X86` and `Wasm32Gcm`: the vector-returning `seal` and `open` on a cipher built with `new` are the same functions, with the tag appended to the ciphertext. `seal` takes a plaintext at least 32 octets short of `usize::MAX`, and `open` returns `Unauthentic` for fewer than 16 octets.
- `Armv8.gcm_aes_spec`, `GcmFused.fused_seal_spec` and `GcmFused.fused_open_spec`: from 512 octets, on the Armv8 AES and PMULL backends, the one-pass kernel leaves `GCTR_K(inc_32(J0), X)` in the buffer. It returns the tag over the associated data and the ciphertext. It hashes with the powers of `H` divided by `x` and reduces each run of eight blocks with two carry-less multiplies. When sealing, it hashes each run one run after encrypting it. The `GcmAead` theorems in the preceding items cover this path.
- `aes128_is_accelerated` and `aes256_is_accelerated`, in the same three: `is_accelerated` returns whether the CPU has the AES instructions, and `false` on wasm32.
- `CtrHost.new128_spec`, `CtrHost.new256_spec` and `CtrHost.apply_spec`: on aarch64 with the AES instructions, `Aes128Ctr::new(key, iv)` and `Aes256Ctr::new(key, iv)` return a `CtrState` at keystream octet 0. It is AES under `key` from the initial counter block `iv`. From octet `o`, `apply(data)` leaves `data` XOR keystream octets `o` to `o + data.length` and returns the `CtrState` at octet `o + data.length`. The keystream is SP 800-38A section 6.5's output blocks `CIPH_K(T_j)`, and the counter blocks step by appendix B.1's increment over all 128 bits, modulo `2^128`. Because each call starts where the last one ended, `CtrMode.XorAt.append` joins consecutive calls, whatever the split.
- `CtrHost.restart_spec`, `CtrX86.restart_spec` and `CtrWasm32.restart_spec`: from any state, `restart(iv)` keeps the key and returns the `CtrState` at keystream octet 0 from the initial counter block `iv`.
- `CtrX86.new128_spec`, `CtrX86.new256_spec` and `CtrX86.apply_spec`: the same on x86_64, for whichever of the AES-NI and bitsliced engines `new` picks, with no hypothesis on the CPU. `CtrX86.batch_apply_spec` is the four-block batch both engines run.
- `CtrWasm32.new128_spec`, `CtrWasm32.new256_spec` and `CtrWasm32.apply_spec`: the same on wasm32, whose only engine is the bitsliced one.
- `CtrAndroid.new128_spec`, `CtrAndroid.new256_spec`, `CtrAndroid.apply_spec` and `CtrAndroid.restart_spec`: the same on aarch64 without `aes`, for whichever of the Armv8 and bitsliced engines `new` picks, with no hypothesis on the CPU.
- `Cgo.<T>.enc_new_spec`, `encrypt_spec`, `dec_new_spec` and `decrypt_spec`, for `<T>` each of `Host`, `X86`, `Wasm32`, `Armv7` and `I686`: `Aes128Enc::new(key)` and `Aes128Dec::new(key)` keep the key's schedule, and `encrypt` and `decrypt` return FIPS 197's `CIPHER` and `INVCIPHER` of the block under it, on every backend the target has. The host's ARMv8 `Aes128Dec` takes `cpuHasAes`, because the aarch64 build with `aes` has no portable fallback. `Cgo.Android` proves the four for aarch64 without `aes`, on whichever of the ARMv8 and bitsliced inverse ciphers `new` picks, with no hypothesis on the CPU.
- `Cgo.<T>.polyval_new_spec`, `hash_padded_spec`, `hash_spec` and `hash_one_spec`: `Uhf::<N>::new(h)` keys POLYVAL with `H = h`, and the three hashes return RFC 8452 section 3's `POLYVAL(H, X_1, ..., X_n)` of their blocks, the rest padded with zeros, on the PMULL kernel and on GHASH through appendix A (`PolyvalSpec.polyval_eq_ghash`).
- `SivBlock.encrypt_spec`, `SivCtr.siv_ctr_with_spec` and `SivHash.hash_segments_spec`: `Aes256Enc` is FIPS 197's AES-256, `siv_ctr` is RFC 8452's AES_CTR with a 32-bit little-endian counter that wraps, and `hash_segments` is POLYVAL over the padded associated data, the padded text and the length block. `SivX86`, `SivWasm32`, `SivArmv7`, `SivI686` and `SivAndroid` hold the same statements for the other backends.
- `Seal.seal_spec` and `Seal.open_spec` of `aes-gcm-siv`: `seal_in_place_detached` and `open_in_place_detached` are RFC 8452's AEAD_AES_256_GCM_SIV encryption and decryption for a buffer of at most `usize::MAX - 16` octets. On a tag mismatch `open` returns `Unauthentic` and zeroes the buffer. `Seal.open_seal` shows that opening a sealed buffer returns the plaintext, and `Vec.seal_vec_spec` and `Vec.open_vec_spec` cover the vector forms. Each statement also holds for the five other targets.
- `CtrMode.encrypt_of_xorAt`: a buffer that is its input XOR the keystream from octet 0 is `Aead.Spec.Ctr.encrypt` of that input, SP 800-38A's CTR encryption, which is also its decryption.

The proofs assume that the instruction models match the CPU and that Charon, Aeneas, `std::arch` and the compiler are correct. The models transcribe the manuals' pseudocode, and recorded known answers check them: the aarch64 ones come from an Apple M5 Max, the x86_64 ones from Rosetta 2 on that machine, not from an Intel or AMD CPU, and the simd128 ones from Node.js on it. On aarch64, the functions that load and store through a pointer are defined by hand. On x86_64 and wasm32, the code builds registers from integers without a pointer, so the extraction covers its loads and stores. The result of the CPU feature check is left unknown, so the theorems cover both answers. The aarch64 counter mode theorems are the exception: they take a CPU with the AES instructions as a hypothesis.

Kani proves the length and counter arithmetic for every input: a ChaCha20 keystream that `fits` stays within the 32-bit block counter, ChaCha20-Poly1305 accepts exactly the plaintexts whose keystream from block 1 fits, and every length GCM accepts keeps its counter blocks from reaching `J0` and its bit lengths within 64 bits. It also proves that the bound the NEON row loads and stores assert is exact for every offset, and that the NEON keystream, over every length up to 321 octets, and the NEON first half block stay in their buffers. The NEON harnesses fix the key, nonce and counter and leave the buffer symbolic, because every offset depends only on the length. Kani has no model of the TBL and SRI intrinsics and reports the wrapping of `vaddq_u32` as an overflow, so the harnesses stub the three with Arm's pseudocode:

```sh
cargo kani -p provisional-chacha20-poly1305
cargo kani -p provisional-aes-gcm
```

On an aarch64 host the `provisional-aes-gcm` run checks the `unsafe` blocks of the AES and PMULL backends. For both key sizes, for `gctr` up to 159 octets and for GHASH up to 159 octets of each input, the calls into the instruction kernels neither panic nor leave their buffers, whatever the instructions return. These bounds reach every loop and the partial block. Three harnesses call `armv8::encrypt_one`, on any block, `armv8::ctr_xor`, on any counter block and two, three or four blocks of any data, and `armv8::ctr_run`, on any counter block and up to 159 octets, with any round keys and 10 or 14 rounds. The 159 octets reach `ctr_run`'s groups of eight, four and one blocks and its partial block. Counter mode runs on all three. An Armv8 schedule holds only 16- or 32-octet keys, so the Armv8 entry points assert 10 or 14 rounds and have no 12-round arm. The harnesses don't reach the one-pass kernel, which runs from 512 octets; its loads and stores go through the same asserted `load_at` and `store_at`, `Armv8.gcm_aes_spec` proves that no assertion fails, and the differential fuzz target runs it up to 16 KiB and one octet. Kani 0.68.0 compiles only for its host, so an x86_64 host checks the AES-NI and PCLMULQDQ backends. Their harnesses keep the aarch64 bounds and stub `aes::x86::available` and `ghash::clmul::available` to report the instructions, and `_mm_aesenc_si128`, `_mm_aesenclast_si128` and `_mm_clmulepi64_si128` to return any value. The AES-NI key schedule is the portable one, so its S-box, `aes::sub_word`, returns any word, as the AESE instruction does in the Armv8 schedule's harness. The harnesses run the key expansion and `encrypt4` for both key sizes, and `x86::encrypt4` on any round keys and blocks with 10 or 14 rounds. `Gcm::ctr` and `Gcm::seal` run up to 159 octets, with `aes::key_expansion` stubbed to return any schedule, and GHASH up to 159 octets of each input. Each key size has its own harness, because with a symbolic key length CBMC ran out of memory. For the same reason, the AES-256 seal takes at most 95 octets of additional data, which still reach every GHASH loop and the partial block. On x86_64, `Aes128Ctr` and `Aes256Ctr` call the same `x86::encrypt4` from safe code, so no harness matches the Armv8 `ctr_xor` one. The inverse cipher of `block::Aes128Dec` has one harness per backend, `armv8_invert_and_decrypt_one_stay_in_bounds` and `aes_ni_invert_and_decrypt_one_stay_in_bounds`, which invert any round keys and decrypt any block with every round count the backend accepts. Each decrypts from the full schedule and from only its first `rounds + 1` keys, as `Aes128Dec` keeps them, with the Armv8 `AESD` and `AESIMC` and the x86 `AESDEC`, `AESDECLAST` and `AESIMC` intrinsics returning any value. On aarch64, POLYVAL runs its own PMULL kernel (`polyval/pmull.rs`), which multiplies by the key directly instead of through GHASH's byte reversal and folds four blocks per reduction. `Polyval::hash_padded(lead, rest)` hashes whole blocks followed by octets that it pads with zeros to a block, so a caller that hashes a header and a body needs no buffer to join them. The kernel reads the blocks in place. When `rest` ends in a partial block and holds 16 octets or more, the kernel loads its last 16 octets and moves the partial block to the front with `TBL`, whose indexes past 15 give zeros. The 1 to 3 blocks after the last group of four take their key powers from a match with fixed arms, so the compiler keeps the powers in registers. `polyval_pmull_hash_stays_in_bounds` runs `Polyval` on 1, 3, 4, 7 and 32 blocks, `Polyval::hash_padded` on two blocks and up to 95 more octets, and `PolyvalBlock` on 1 and 3, under any key, with `PMULL`, `PMULL2` and `TBL` returning any value. Elsewhere POLYVAL is safe code over GHASH's key. The Lean theorems `AesGcm.Cgo.<T>.decrypt_spec` and `hash_padded_spec` cover the inverse cipher and this kernel. The WebAssembly backend is safe code, and the harnesses leave it out.

For GCM-SIV, `armv8_siv_ctr_stays_in_bounds` calls `armv8::siv_ctr` with any round keys, 10 or 14 rounds, any initial block and up to 159 octets, which reaches the eight-block pass, the single blocks and the partial block. `polyval_pmull_hash_segments_stays_in_bounds` calls `Polyval::hash_segments` on up to 95 octets of associated data and of text. The Lean extraction of `aes-gcm` covers `Aes256Enc`, `siv_ctr` and `hash_segments` on every backend, and the existing theorems still hold over it, and the `Siv` theorems state what those three compute.

## Benchmarks

`bench/` counts the instructions retired, cycles and heap allocations of each operation against `chacha20poly1305` and RustCrypto's `aes-gcm`, and of AES-GCM against `ring` 0.17.14 and `aws-lc-rs` 1.19.0 too, under `/usr/bin/time -l` on macOS. XChaCha20-Poly1305 derives its key for every message, and the other AEADs reuse one key. `hchacha`, `chacha20-N` and `poly1305-N` time the parts of XChaCha20-Poly1305 on their own. `measure` runs each case with zero and with `N` iterations and divides the difference by `N`, so setup and process start cancel. It keeps the smallest count of the repetitions, because other load only adds. `N` is 400,000,000 divided by the message length plus 256, from 2,000 to 1,000,000, and `--reps R` sets the repetitions, 3 by default and at most 20. Messages run up to 1 MiB. The benchmark is a workspace of its own, so the RustCrypto releases stay out of the repository's lockfile:

```sh
cargo build --release --manifest-path libs/aead/bench/Cargo.toml
libs/aead/bench/target/release/measure
```

On ARMv8, AES-GCM key setup also computes `H^2` to `H^8` for GHASH's eight-block passes, so it costs more than key setup in RustCrypto's `aes-gcm`: on an Apple M5 Max, AES-128-GCM key setup takes 458 to 478 cycles against 304 to 318. Computing them at a key's first record of 128 octets or more instead makes each shorter record before it multiply block by block, and sealing 64 octets then takes 221 cycles, so `aes-gcm` computes them with the key.

From 512 octets, on the Armv8 AES and PMULL backends, `aes-gcm` runs counter mode and GHASH in one pass over each run of eight blocks, as ring and aws-lc do, so the AES and carry-less multiply instructions issue together. GHASH multiplies by the powers of `H` divided by `x`, which leaves two carry-less multiplies to reduce each run, against three in a reduction that has no such twist. Sealing hashes each run after the next one is encrypted, so a run's stores have left before its loads. Under 512 octets the separate passes are faster. The one-pass kernel and its dispatch (`Aes::gcm`) stay out of line, so the short path keeps its code.

AES-GCM takes these cycles per message on an Apple M5 Max, measured in December 2026 on a shared machine:

| Operation | `aes-gcm` | RustCrypto's `aes-gcm` | ring 0.17.14 | aws-lc-rs 1.19.0 |
| --- | ---: | ---: | ---: | ---: |
| AES-128-GCM seal, 64 octets | 109 | 91 | 164 | 233 |
| AES-128-GCM open, 64 octets | 82 | 79 | 145 | 223 |
| AES-128-GCM seal, 512 octets | 346 | 450 | 442 | 428 |
| AES-128-GCM open, 512 octets | 313 | 392 | 466 | 419 |
| AES-128-GCM seal, 1 KiB | 523 | 805 | 699 | 625 |
| AES-128-GCM open, 16 KiB | 6,242 | 11,225 | 9,031 | 6,534 |
| AES-256-GCM seal, 1 KiB | 613 | 822 | 720 | 684 |
| AES-256-GCM seal, 16 KiB | 7,421 | 11,774 | 8,675 | 7,436 |
| AES-256-GCM open, 16 KiB | 7,546 | 11,805 | 9,088 | 7,705 |

Sealing and opening 64 octets trail RustCrypto's `aes-gcm`, by 18 and 3 cycles. From 512 octets `aes-gcm` takes the fewest cycles of the four.

`aes128ctr-N` runs `N` octets of counter mode in `aes_gcm::ctr::Aes128Ctr` and in RustCrypto's `ctr` 0.10.1 over `aes` 0.9.4. Each message gets a new key, as Tor's onion service handshakes and descriptors do. `aes128ctr-stream-N` keeps eight keyed ciphers and runs `N` octets through one of them in turn, as each relay crypto layer of a circuit and the padding stream do. A call starts where the last call on that cipher ended.

`Ctr` holds only the key form its engine reads. On ARMv8 it holds the AES instructions' round keys, which fill the 15 slots of AES-256 for both key sizes, and the keystream block of a call's last partial block. The next call XORs its first octets with the rest of that block and encrypts no block for them. What is left then takes one of four paths:

- One whole block goes to `encrypt_one`, which encrypts one block.
- Two to four whole blocks go to `ctr_xor`, which encrypts their counter blocks side by side and XORs the data in the vector registers.
- Anything longer goes to `ctr_run` in one call. It encrypts eight blocks at a time, then four, then one at a time, and XORs each group into a slice of the buffer that is exactly the group's length. `Ctr` keeps the keystream block of a last partial block, which `ctr_run` returns.
- A short partial block, under 16 octets, runs on `encrypt_one`, and `Ctr` keeps its keystream block.

`ctr_xor` and `ctr_run` increment only the low 32 bits of the counter block, so `Ctr` takes them only when the low word doesn't wrap inside the input. Otherwise 17 to 63 octets that end in a partial block go to the four-block kernel, and anything longer runs on the eight-block `gctr` kernel that GCM uses, in runs that end where the low word wraps and carry into the upper 96 bits. `gctr` encrypts its counter block `J0` for GCM's tag and the buffer from the block after it, so `Ctr` passes the first block's counter as `J0` and XORs the first block with the tag block.

`ctr_run` takes a slice for each group because `gctr`, which indexes the whole buffer, checks the bounds of every block it loads and stores, at three instructions a block. Over a slice of the group's length the compiler checks once per group. `ctr_run` also encrypts no `J0` and loads the round keys once for the last partial block, where `gctr` and `encrypt_one` load them again. `ctr_xor` and `ctr_run` share one group kernel, `ctr_group`, and `gctr`'s partial block and `ctr_run`'s share `xor_tail`. `xor_tail` is always inlined: out of line, `gctr` and `ctr_run` each call it, and a keyed 100-octet call takes 13 more instructions without LTO.

The XOR outside the kernels takes 8 octets at a time. `encrypt_one` stays out of line, because inlining it costs a 16-octet call 11 instructions. The one-block check runs before the check for two to four blocks, because the other order costs a 1-octet call 16 instructions.

With AES-NI, `Ctr` holds the round keys and encrypts four blocks a call. The bitsliced engine holds one bitsliced round key per round, 11 for AES-128 and 15 for AES-256, and also encrypts four blocks a call. Both keep the rest of the last batch's keystream, so a message split across calls encrypts no extra blocks. Where the build enables the AES instructions for the whole crate, as on Apple's aarch64 targets, the bitsliced engine is left out unless the `kat` feature asks for it. On an Apple M5 Max an `Aes128Ctr` or `Aes256Ctr` takes 288 octets, against 400 for `ctr` 0.10.1 over `aes` 0.9.4 with the same features. Where the instructions are detected at run time it takes 800 octets for AES-128 and 1,056 for AES-256, which is the bitsliced engine's size.

Counter mode takes these instructions and cycles on the same machine in December 2026, with fat LTO and under a load average of about 7. The instructions are medians or the least of three runs, and the cycles the least of three:

| Operation | `Aes128Ctr` | RustCrypto's `ctr` with `aes` |
| --- | ---: | ---: |
| Key setup and 100 octets | 484 instructions, 88 cycles | 924 instructions, 339 cycles |
| Key setup and 509 octets | 1,206 instructions, 202 cycles | 1,916 instructions, 545 cycles |
| Key setup and 1 KiB | 1,943 instructions, 286 cycles | 2,997 instructions, 701 cycles |
| Key setup and 16 KiB | 27,148 instructions, 3,217 cycles | 38,522 instructions, 5,537 cycles |
| Keyed, 1 octet | 72 instructions, 8 cycles | 70 instructions, 11 cycles |
| Keyed, 7 octets | 134 instructions, 19 cycles | 123 instructions, 22 cycles |
| Keyed, 16 octets | 86 instructions, 11 cycles | 105 instructions, 12 cycles |
| Keyed, 20 octets | 161 instructions, 22 cycles | 171 instructions, 31 cycles |
| Keyed, 32 octets | 136 instructions, 15 cycles | 141 instructions, 18 cycles |
| Keyed, 48 octets | 161 instructions, 18 cycles | 179 instructions, 21 cycles |
| Keyed, 64 octets | 186 instructions, 21 cycles | 216 instructions, 24 cycles |
| Keyed, 100 octets | 341 instructions, 39 cycles | 365 instructions, 49 cycles |
| Keyed, 128 octets | 308 instructions, 36 cycles | 360 instructions, 53 cycles |
| Keyed, 509 octets | 1,045 instructions, 118 cycles | 1,346 instructions, 189 cycles |
| Keyed, 1 KiB | 1,778 instructions, 203 cycles | 2,432 instructions, 352 cycles |
| Keyed, 16 KiB | 26,985 instructions, 3,225 cycles | 37,960 instructions, 5,146 cycles |

`Aes128Ctr` takes fewer cycles at every length. At 1 and 7 octets it retires up to 11 more instructions than `ctr`: the buffered keystream and the choice of path cost instructions that run alongside the AES instructions.

On wasm32 under Node.js, where AES runs bitsliced, 509 octets of keystream from a keyed `Ctr` take 3.98 µs against 2.61 µs for `ctr` with `aes`. With the `simd128` target feature they take 2.14 µs against 2.48 µs.

AES-256-GCM-SIV takes these instructions per message on the same machine in December 2026, the median of five runs of keyed ciphers, against RustCrypto's `aes-gcm-siv` 0.12.1. Peak memory is the same for both, and the heap holds 3,568 octets for the bench's 8 ciphers against 5,472:

| Operation | `aes-gcm-siv` | RustCrypto's `aes-gcm-siv` |
| --- | ---: | ---: |
| Seal, 0 octets | 953 | 1,306 |
| Seal, 64 octets | 1,249 | 1,606 |
| Open, 64 octets | 1,300 | 1,665 |
| Seal, 2 KiB | 7,267 | 8,656 |
| Open, 2 KiB | 7,361 | 8,664 |
| Refuse a forged tag, 2 KiB | 7,521 | 14,427 |
| Seal, 16 KiB | 50,936 | 59,513 |

Each message derives its record keys with the counter kernel, eight blocks a pass, and hashes the associated data and the text in place with the four-block PMULL POLYVAL. An `Aes256GcmSiv` holds 241 octets on every target, its key-generating key's round keys and the backend, against 480 for RustCrypto's on aarch64 and x86_64. The bitsliced backend slices the round keys on each call in place of keeping a sliced schedule.

## License

MIT or Apache-2.0, at your option.
