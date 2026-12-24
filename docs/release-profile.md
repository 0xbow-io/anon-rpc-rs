# Release profile

The root `Cargo.toml` builds release with `opt-level = "z"`, fat LTO and one codegen unit. It sets `opt-level = 3` for the crates where a bootstrap, a Tor circuit and an HTTPS request spend their CPU time, and for the final crates of the native libraries. This page gives the measurements behind each row and the method, so the table can be checked again when a crate changes.

## Method

Each crate's benchmark workspace was built with the release profile: global `z`, fat LTO, one codegen unit and the TLS and crypto rows at 3. The crate under test took `z`, `s`, `2` and `3` in turn. `bench/profile/sweep.sh` does this: it reads the root release profile with `bench/profile/shipped_profile.py`, passes it to cargo as `--config` values, and runs the bench under `/usr/bin/time -l`. Instruction counts lead, because other builds shared the machine; wall times are the minimum over the bench's rounds.

`bench/profile/crate_sizes.py` charges each text symbol of a linked binary the bytes up to the next symbol and groups them by crate, as cargo-bloat does. Code that LTO inlines into another crate's function counts toward that crate. `bench/profile/libsize.sh` reports a library's linked bytes, its bytes after stripping local symbols, and their gzip size.

In each benchmark the bench binary was the final crate, at the global level. So the following rows show a crate's level before the merge, and [Final crates](#final-crates) shows what the merged pass adds.

## Per-crate results

Apple M5 Max, aarch64-apple-darwin, 2026-12-20, load average 11 to 44. Instructions are the minimum over the runs; the ratio is level 3 against `z`. Text is the crate's bytes in the bench binary.

| Crate | Bench and case | `z` | `s` | `2` | `3` | 3/z | Text at `z`, `3` |
|---|---|---:|---:|---:|---:|---:|---:|
| anon-rpc-tor | directory bench, whole process, instructions | 107.01G | 70.98G | 60.34G | 57.76G | 0.540 | 46,880, 87,344 |
| anon-rpc-tor | directory bench, bootstrap, ms | 68.58 | 40.54 | 33.96 | 34.23 | 0.499 | |
| anon-rpc-tor | cell bench, CERTS parse, ns | 89.9 | 20.0 | 17.8 | 17.0 | 0.189 | 24,956, 41,372 |
| sha1-digest | cell bench, relay cell encrypt over 3 hops, ns | 470.9 | 526.6 | 300.3 | 302.6 | 0.643 | 2,440, 2,796 |
| ct-base64 | directory bench, whole process, instructions | 107.03G | 103.91G | 103.74G | 103.72G | 0.969 | 1,196, 1,644 |
| inflate-decoder | zlib level 6 consensus, ms | 3.783 | 2.865 | 2.415 | 2.231 | 0.590 | 9,556, 15,020 |
| zstd-decoder | 1 MiB records at level 3, µs | 1,862.9 | 1,026.9 | 828.7 | 670.4 | 0.360 | 21,232, 33,928 |
| provisional-json | read a `Value`, instructions per call | 1,019,918 | 772,157 | 715,067 | 706,214 | 0.692 | 32,104, 52,640 |
| provisional-json | write a `Value`, instructions per call | 394,333 | 195,383 | 186,930 | 186,762 | 0.474 | |
| http-url | parse an RPC URL, instructions | 5,156 | 3,264 | 3,152 | 3,137 | 0.608 | 8,212, 17,024 |
| http1 | read a 10-header head, ns | 412.0 | 302.7 | 297.4 | 301.1 | 0.731 | 3,616, 4,160 |
| tls-stream, poll-loop, channel | 1 MiB echo over TLS, whole process, instructions | 750.4M | 734.6M | 729.6M | 734.2M | 0.978 | poll-loop 20,628, 31,736 |
| poll-loop | 1,000 timers by 20 rounds, median of 4 runs, instructions | 93.47M | | | 83.25M | 0.891 | 11,764, 17,264 |
| TLS and crypto group | Floor TLS 1.3 handshake, X25519, instructions | 16.02M | 9.01M | 5.66M | 5.68M | 0.354 | bench text 1,257,672, 1,468,768 |

`channel` showed no change at any level, so it stays at `z`. The poll-loop throughput cases spend their time in the kernel, and their runs spread wider than any level's change. The http1 chunked body decoder stays slower than a loop over httparse's `parse_chunk_size` at every level (837 against 674 ns), so that gap is in the code.

## Final crates

cargo builds every dependency of an LTO library as bitcode only (`-C linker-plugin-lto`). rustc runs the ThinLTO pre-link pipeline on that bitcode, which leaves loop and SLP vectorization, unrolling and most inlining across crates to the link step. The fat LTO link step runs at the final crate's level, and at `z` rustc turns both vectorizers off. With `anon-rpc-c-abi` and `anon-rpc-node` at `z`, the rows of 3 got no vectorized code. The `encode_whole` function of `ct-base64` compiled to a loop of `ldrb` and `csel` per symbol in place of `ld3` and `st4`. A crate at `z` or `s` keeps its functions marked for size, so the merged pass doesn't vectorize or unroll them at any final level.

`bench/profile/kernels` builds one binary the way the libraries build, with a caller crate at 3 in place of `anon-rpc` and `anon-rpc-tor`. `bench/profile/kernels.sh` builds it with the final crate at a given level. `bench/profile/kernels_measure.py` times each kernel in each build: 5 interleaved runs and the median per call, on an Apple M5 Max on 2026-12-22 at a load average of 3 to 8. Instructions and cycles per call, final crate at `z`, 2 and 3:

| Kernel | Instructions, `z` | 2 | 3 | Cycles, `z` | 2 | 3 |
|---|---:|---:|---:|---:|---:|---:|
| Base64 encode, 16 KiB | 399,565 | 35,658 | 35,657 | 53,102 | 8,432 | 8,419 |
| Base64 decode, constant time, 16 KiB | 820,588 | 164,930 | 164,915 | 118,317 | 30,169 | 30,249 |
| ML-KEM-768 encapsulation | 261,552 | 149,536 | 127,900 | 49,002 | 32,216 | 30,111 |
| ML-KEM-768 decapsulation | 276,180 | 121,498 | 87,374 | 47,328 | 23,975 | 20,285 |
| Consensus parse | 161,078,192 | 122,016,815 | 122,132,926 | 29,024,131 | 23,585,893 | 23,741,178 |
| Microdescriptor parse | 340,319,946 | 233,801,385 | 233,578,347 | 56,342,106 | 41,994,855 | 42,256,802 |
| HTTP response head, 11 headers | 8,281 | 7,796 | 7,796 | 1,319 | 1,246 | 1,248 |
| P-256 ECDH | 1,032,505 | 1,032,596 | 998,301 | 228,918 | 229,280 | 224,363 |

The consensus and microdescriptor parsers spend the difference in the constant-time Base64 decode. The other kernels use intrinsics or don't vectorize, and stay within 1.1% of instructions at every level. They are SHA-1, SHA-2, SHA-3, ChaCha20-Poly1305, AES-GCM and CTR, X25519, Ed25519, zstd, inflate, JSON, the relay cell crypto and the variable-time Base64 decode. Level 2 matches 3 except in ML-KEM, whose NTT 3 unrolls further, for 15% fewer cycles in decapsulation.

The final crates take 3. `bench/profile/libs.sh` builds the four native libraries as the release does, and `bench/profile/libsize.sh` measures them, in bytes. The disassembly of each library shows the same vector code in these kernels as the bench at 3. beta.3 built Android as `libanon_rpc_jni.so`, and its iOS slice isn't at hand, so its macOS static library stands in:

| Library | Final at `z`, linked | At 3, linked | Change | At 3, stripped | beta.3, linked | beta.3, stripped |
|---|---:|---:|---:|---:|---:|---:|
| C ABI, aarch64-apple-darwin | 3,798,592 | 4,001,696 | +5.3% | 3,465,480 | 18,120,128 | 10,800,888 |
| C ABI, aarch64-apple-ios, static | 10,621,424 | 10,781,544 | +1.5% | | 17,861,048 | |
| C ABI, aarch64-linux-android | 4,185,904 | 4,283,152 | +2.3% | 3,469,232 | 9,895,480 | 9,895,480 |
| Node add-on, darwin-arm64 | 3,812,352 | 4,015,568 | +5.3% | 3,466,288 | 12,519,056 | 8,863,840 |

At 2 the libraries take 0.8% to 2.7% more than at `z`. The browser module's build script sets its own levels, as [Browser bundle](#browser-bundle) shows. The `anon-rpc-specifier` tool keeps `z`: it publishes and reads the specifier contract and runs none of these kernels on a hot path.

## Rows for the wipes

Three rows, `ct-choice`, `ct-wipe` and `provisional-hkdf`, are there for the stack wipes, not for speed. The hash, MAC and cipher kernels size the wipes that follow them from the frames they take when inlined. At `z` they stay out of line and spill state that the wipes don't reach. The residue example of `ct-wipe` reads the stack and the freed heap blocks after each secret is wiped, and at `z` it found copies in 12 cases. With these rows and the `sha2-hmac`, `keccak-kmac`, `provisional-aes-gcm` and `provisional-chacha20-poly1305` rows, it finds none:

```sh
cargo run --release --locked -p ct-wipe --example residue
```

The `residue` job of `ci.yml` runs it on x86_64 Linux, where the frames, the red zone and the callee-saved registers differ from aarch64.

## Whole-profile alternatives

`anon-rpc-c-abi` for aarch64-apple-darwin at the direct branch tip `0e95c9e3`, stripped of local symbols:

| Profile | Linked bytes | Stripped bytes | Against the release at that tip |
|---|---:|---:|---:|
| Release at that tip (`z`, TLS and crypto rows at 3) | 10,654,464 | 7,626,552 | |
| That release plus the per-crate rows | 10,673,408 | 7,675,752 | +0.6% stripped |
| `s`, same rows | 10,907,536 | 8,834,600 | +15.8% |
| `2`, same rows | 12,572,240 | 10,535,944 | +38.1% |
| `3` throughout | 12,855,360 | 10,866,072 | +42.5% |

The per-crate rows added 0.6% because at that tip only `http-url`, `http1`, `tls-stream` and `poll-loop` linked into that library. The first-party Tor client and its decoders linked only into the browser bundle. A wasm module built at global `z` with the same rows shows their cost where the whole client links. It measures 1,967,005 bytes, against 1,779,028 at `z` and 2,036,333 at 3. Its directory load in Node takes 57.0 ms, against 144.5 ms at `z` and 55.9 ms at 3.

## Target CPU

- aarch64-apple-darwin defaults to `apple-m1`.
- aarch64-apple-ios defaults to the A7 feature set, which matches the A9, the oldest CPU iOS 15 runs on.
- aarch64-linux-android defaults to plain ARMv8.0 with NEON. The AES, SHA-2 and CRC-32 kernels in `libs/` detect those extensions at run time, and a higher target CPU refuses devices that lack them.
- x86_64 targets default to SSE2. Under Rosetta, which counts translated instructions and only roughly guides, `x86-64-v2` cut the inflate bench process a further 6.4% at level 3. The AES-NI and PCLMULQDQ paths detect those extensions at run time. The release keeps the default.

## Browser bundle

The browser downloads the bundle before its first call, so `impl/tor-worker/build.sh` trades speed for size where the speed buys little. It builds `anon-rpc-tor-wasm` at global 3 with `simd128` and sets `s` for the parsers, the protocol state machines and the verify-only public-key crates: `ecc-ecdsa`, `ecc-p256`, `ecc-p384`, `http1`, `http2`, `inflate-decoder`, `ml-dsa-verify`, `provisional-json`, `rsa-verify`, `tls-client`, `tls-client-floor` and `x509-verify`. The Tor client, its decoders and every crate that handles secrets stay at 3, so the stack wipes keep their inlined frames.

At `s`, the verify-only crates still beat the RustCrypto crates tor-js uses at 3, in instructions per verify on aarch64:

| Verify | Ours at 3 | Ours at `s` | RustCrypto at 3 |
|---|---:|---:|---:|
| P-256 ECDSA | 1,248,318 | 1,745,271 | 2,083,210 |
| P-384 ECDSA | 4,747,007 | 6,215,169 | 8,407,722 |
| RSA-2048 PKCS#1 | 433,269 | 465,633 | 894,662 |

The bundle carries the module deflated by zopfli, which `impl/bun.lock` pins, and inflates it with `DecompressionStream("deflate-raw")` into `WebAssembly.compileStreaming`. Against the module inlined as plain base64 at global 3, and tor-js 06fab6e's anon-rpc worker bundle:

| Bundle | Raw bytes | gzip -9 | brotli -q 11 | Directory load in Node, median ms |
|---|---:|---:|---:|---:|
| This profile, deflated | 1,021,504 | 758,984 | 749,595 | 52.5 |
| Global 3, base64 | 3,049,190 | 1,118,400 | 880,943 | 52.1 |
| tor-js | 2,499,330 | 979,300 | 784,857 | 389.4 |

The module sorts the directory with `anon_rpc_tor::order` in place of core's slice sorts, whose instances took 228 KB of it. binaryen's `wasm-opt` shrank the module by 5% raw but by under 1% after brotli, so the build doesn't add it. A module built at `s` throughout measures 1,488,970 bytes and loads the directory in 69.4 ms. The bootstrap crates at 3 bring that back to 52 ms for 300 KB.
