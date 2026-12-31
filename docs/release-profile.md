# Release profile

The root `Cargo.toml` builds release with `opt-level = "z"`, fat LTO and one codegen unit. It sets `opt-level = 3` for the crates where a bootstrap, a Tor circuit and an HTTPS request spend their CPU time, for the codecs a native host's call runs through, and for the final crates of the native libraries. This page gives the measurements behind each row and the method, so the table can be checked again when a crate changes.

## Method

Each crate's benchmark workspace was built with the release profile: global `z`, fat LTO, one codegen unit and the TLS and crypto rows at 3. The crate under test took `z`, `s`, `2` and `3` in turn. `bench/profile/sweep.sh` does this: it reads the root release profile with `bench/profile/shipped_profile.py`, passes it to cargo as `--config` values, and runs the bench under `/usr/bin/time -l`. Instruction counts lead, because other builds shared the machine; wall times are the minimum over the bench's rounds.

`bench/profile/crate_sizes.py` charges each text symbol of a linked binary the bytes up to the next symbol and groups them by crate, as cargo-bloat does. Code that LTO inlines into another crate's function counts toward that crate. `bench/profile/libsize.sh` reports a library's linked bytes, its bytes after stripping local symbols, and their gzip size.

In each benchmark the bench binary was the final crate, at the global level. So the following rows show a crate's level before the merge, and [Final crates](#final-crates) shows what the merged pass adds. [Calls through the C ABI](#calls-through-the-c-abi) measures the crates of a native call in the library as it ships, final crate included.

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

`channel` showed no change at any level here, and through the C ABI its levels 2 and 3 cost the burst instructions, so it stays at `z`. The poll-loop throughput cases spend their time in the kernel, and their runs spread wider than any level's change. The http1 chunked body decoder stays slower than a loop over httparse's `parse_chunk_size` at every level (837 against 674 ns), so that gap is in the code.

### Mixnet crates

The crates that only the native Nym and Nox clients use were swept the same way on an Apple M5 Max on 2026-12-31. The values are instructions for the whole process, the minimum of 3 runs, and the text is the crate's bytes in the bench binary.

| Crate | Bench and case | `z` | `s` | `2` | `3` | 3/z | Text at `z`, `3` |
|---|---|---:|---:|---:|---:|---:|---:|
| blake3-hash | `b3-lthash-150`, 100,000 operations | 1.582G | 1.420G | 1.150G | 1.152G | 0.728 | 61,100, 100,060 |
| blake2-hash | `b2-mac256` over 2 KiB, 200,000 operations | 5.889G | 5.527G | 5.302G | 5.304G | 0.901 | 13,432, 13,224 |
| aes-gcm-siv-aead | AES-256-GCM-SIV seal of 1 KiB, 200,000 times | 1.230G | 0.901G | 0.883G | 0.882G | 0.718 | 2,592, 3,820 |
| websocket-client | the `bench` example | 642.7M | 564.2M | 541.1M | 542.1M | 0.843 | 1,812, 1,732 |
| tcpip-client | the `cpu` example, 200 rounds | 659.9M | 574.2M | 542.1M | 541.9M | 0.821 | 8,956, 8,608 |
| anon-rpc-nym | the `lioness-encrypt` timing check, 20,000 samples | 12.998G | 12.949G | 12.732G | 12.746G | 0.981 | 10,324, 21,824 |
| anon-rpc-nox | the `packet-secret` timing check, 4,000 samples | 26.643G | 26.455G | 26.220G | 26.181G | 0.983 | 8,196, 19,728 |

Levels 2 and 3 agree within 0.2%, so these crates take 3 like the other rows. The two client crates spend most of their time in `ecc-25519` and the hash and cipher crates, which have rows of their own.

## Calls through the C ABI

`anon-rpc`, `anon-rpc-wire`, `http2` and `channel` run on every native call: the worker's fetch path, the wire codec that each host's JSON crosses, the HTTP/2 framing and the mailboxes between the host and the network thread. They were measured in the C ABI library for aarch64-apple-darwin, built as `release.yml` builds it, `cargo rustc --release -p anon-rpc-c-abi --crate-type cdylib`, with one crate's level given by `--config`. One change only: the direct worker trusted a test root in place of the Mozilla roots, so it could reach a loopback server. A C caller made the calls as the Swift and Kotlin hosts do: `anon_rpc_worker_fetch`, a completion queue, and `anon_rpc_body_try_read` before a notify. The servers were hyper 1 over rustls on loopback, TLS 1.3, with seven origins offering `http/1.1` alone or `h2` and `http/1.1`. The cases:

- Later call: 500 sequential calls with a 200-byte answer under one isolation key, after 50 warm calls. Over HTTP/2, a pair of calls opens the shared connection first.
- 1 MiB body: 40 sequential calls on a kept connection, each reading a 1 MiB body whole.
- Burst: 20 rounds of the first screen's 71 calls to the seven origins at once, each round under a new key, so each origin shakes hands and shares one HTTP/2 connection.

Instructions per call for the whole process, the median of 5 interleaved runs per arm, 10 for each crate's row at 3 and for both rows together, and 15 for the levels before, on an Apple M5 Max on 2026-12-24 at load averages from 11 to 19. Half the range of the runs was 0.2% to 0.7% for the burst, 1% to 4% for the later calls and up to 10% for the HTTP/2 bodies. `__text` is the library's text section in bytes.

| Crate at | Later, HTTP/1.1 | Later, HTTP/2 | 1 MiB, HTTP/1.1 | 1 MiB, HTTP/2 | Burst, HTTP/2 | `__text` |
|---|---:|---:|---:|---:|---:|---:|
| All four as before: `anon-rpc` 3, the others `z` | 189,188 | 195,350 | 6,510,702 | 5,817,388 | 361,362 | 2,947,648 |
| `http2` at `s` | 185,343 | 189,557 | 6,524,619 | 5,813,036 | 357,202 | 2,946,944 |
| `http2` at 2 | 186,033 | 186,708 | 6,522,323 | 5,793,492 | 355,490 | 2,947,264 |
| `http2` at 3 | 188,112 | 190,810 | 6,531,250 | 5,795,058 | 354,658 | 2,947,008 |
| `anon-rpc-wire` at `s` | 182,572 | 191,311 | 6,502,328 | 5,793,294 | 357,025 | 2,960,192 |
| `anon-rpc-wire` at 2 | 181,177 | 188,340 | 6,508,645 | 5,804,199 | 356,590 | 2,977,216 |
| `anon-rpc-wire` at 3 | 185,184 | 188,538 | 6,512,980 | 5,728,350 | 355,450 | 2,971,776 |
| `channel` at `s` | 185,434 | 193,152 | 6,505,131 | 5,768,800 | 361,017 | 2,947,456 |
| `channel` at 2 | 185,646 | 194,893 | 6,532,118 | 5,724,325 | 362,254 | 2,931,456 |
| `channel` at 3 | 189,752 | 194,596 | 6,525,041 | 5,841,149 | 362,797 | 2,931,584 |
| `http2` and `anon-rpc-wire` at 3 | 186,126 | 187,889 | 6,500,903 | 5,846,790 | 349,572 | 2,970,368 |
| The same, `anon-rpc` at `z` | 191,000 | 193,279 | 6,869,151 | 6,430,164 | 364,355 | 2,773,120 |
| The same, `anon-rpc` at `s` | 186,221 | 188,450 | 6,505,782 | 5,775,938 | 356,585 | 2,864,960 |
| The same, `anon-rpc` at 2 | 185,643 | 188,236 | 6,529,049 | 5,852,514 | 352,020 | 2,994,944 |

The burst is the case whose runs spread least, and it moved by more than their spread: `http2` at 3 cut it by 1.9% and `anon-rpc-wire` at 3 by 1.6%, together by 3.3%, for 22,720 bytes of text, 0.8% of the library. The later calls and the 1 MiB bodies moved within their spread at every level. Both crates take 3. `anon-rpc` keeps its row: at `z` the burst takes 4.2% more and a 1 MiB body 6% to 10% more, and at `s` the burst 2.0% more, for 3.5% less text. `channel` stays at `z`. The released libraries, stripped of local symbols, in bytes, before and after the two rows:

| Library | Before, linked | After, linked | Before, stripped | After, stripped | Change, stripped |
|---|---:|---:|---:|---:|---:|
| C ABI, aarch64-apple-darwin | 4,478,544 | 4,470,864 | 3,880,104 | 3,896,328 | +0.42% |
| C ABI, aarch64-apple-ios, static | 11,399,128 | 11,381,064 | | | |
| C ABI, aarch64-linux-android | 4,817,544 | 4,799,448 | 3,906,192 | 3,924,368 | +0.47% |
| Node add-on, darwin-arm64 | 4,511,792 | 4,507,520 | 3,897,424 | 3,913,680 | +0.42% |

Mach-O segments grow in 16 KiB pages, so a stripped Mach-O library moves in steps of that size. The Node add-on runs the same crates through `provisional-node-api`. Its calls, counted the same way through the add-on's own exports in Node 24, spread by 2% to 11%, and neither `provisional-node-api` at `s`, 2 or 3 nor the two rows above moved them by more than that, so `provisional-node-api` stays at `z`. `anon-rpc-catalog` and `ct-hex` leave no code of their own in the library, and `platform-dirs` and `provisional-os-entropy` run once for each worker or handshake, so they stay at `z`. The row of `anon-rpc-tor-native` came with the row of `anon-rpc-tor` and has no measurement of its own: a direct call doesn't run it.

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

### Local symbols

The final crates also set `strip = "symbols"`, which drops the local symbols of the shared libraries and of the `anon-rpc-specifier` tool and keeps every export. Cargo's default for a release build drops only debug information. `bench/profile/libs.sh` built each library both ways, in bytes:

| Library | Cargo's default | `strip = "symbols"` | Change |
|---|---:|---:|---:|
| C ABI, aarch64-apple-darwin | 4,514,624 | 3,929,568 | -13.0% |
| C ABI, aarch64-linux-android | 4,859,136 | 3,970,680 | -18.3% |
| Node add-on, darwin-arm64 | 4,550,704 | 3,947,040 | -13.3% |

The iOS static library doesn't change. To read symbols from a library, such as with `crate_sizes.py`, build it with `--config 'profile.release.package.anon-rpc-c-abi.strip="none"'`.

## Rows for the wipes

Three rows, `ct-choice`, `ct-wipe` and `provisional-hkdf`, are there for the stack wipes, not for speed. The hash, MAC and cipher kernels size the wipes that follow them from the frames they take when inlined. At `z` they stay out of line and spill state that the wipes don't reach. The residue example of `ct-wipe` reads the stack and the freed heap blocks after each secret is wiped, and at `z` it found copies in 12 cases. With these rows and the `sha2-hmac`, `keccak-kmac`, `provisional-aes-gcm` and `provisional-chacha20-poly1305` rows, it finds none:

```sh
cargo run --release --locked -p ct-wipe --example residue
```

The `residue` job of `ci.yml` runs it on x86_64 Linux, where the frames, the red zone and the callee-saved registers differ from aarch64.

## Whole-profile alternatives

`anon-rpc-c-abi` for aarch64-apple-darwin at this profile and with the global level changed, every row kept, with the instructions per call of [Calls through the C ABI](#calls-through-the-c-abi), the median of 5 interleaved runs:

| Global level | Linked bytes | Stripped bytes | `__text` | Later, HTTP/2 | 1 MiB, HTTP/2 | Burst, HTTP/2 |
|---|---:|---:|---:|---:|---:|---:|
| `z`, the release | 4,470,864 | 3,896,320 | 2,968,576 | 187,463 | 5,816,617 | 349,696 |
| `s` | 4,471,392 | 3,896,312 | 2,967,552 | | | |
| `2` | 4,431,952 | 3,863,224 | 2,947,840 | 186,582 | 5,831,465 | 353,753 |
| `3` | 4,432,224 | 3,863,208 | 2,947,264 | 184,919 | 5,760,667 | 352,210 |

At 2 or 3 throughout, the library takes 0.7% less text than the release. The burst takes 0.7% to 1.2% more instructions at 2 and 3 than at the release, past its runs' spread of 0.4%, and the later calls and bodies move within their spread. `s` changes nothing, because almost every crate it would change has a row. The release keeps `z` with its rows.

## Target CPU

- aarch64-apple-darwin defaults to `apple-m1`.
- aarch64-apple-ios defaults to the A7 feature set, which matches the A9, the oldest CPU iOS 15 runs on.
- aarch64-linux-android defaults to plain ARMv8.0 with NEON. The AES, SHA-2 and CRC-32 kernels in `libs/` detect those extensions at run time, and a higher target CPU refuses devices that lack them.
- x86_64 targets default to SSE2. Under Rosetta, which counts translated instructions and only roughly guides, `x86-64-v2` cut the inflate bench process a further 6.4% at level 3. The AES-NI and PCLMULQDQ paths detect those extensions at run time. The release keeps the default.

## Browser bundle

The browser downloads the bundle before its first call, so `impl/tor-worker/build.sh` trades speed for size where the speed buys little. It builds `anon-rpc-tor-wasm` at global 3 with `simd128` and sets `s` for the TLS, JSON and HTTP/2 parsers and state machines and the verify-only public-key crates: `ecc-ecdsa`, `ecc-p256`, `ecc-p384`, `http2`, `ml-dsa-verify`, `provisional-json`, `rsa-verify`, `tls-client`, `tls-client-floor` and `x509-verify`. The Tor client, its decoders, the gzip body decoder (`http1` over `inflate-decoder`) and every crate that handles secrets stay at 3, so the stack wipes keep their inlined frames.

The worker asks for gzip and decodes each gzip answer with the `Gunzip` decoder of `http1` over `inflate-decoder`. The `gunzip` example of the `http1` fuzz workspace, built for wasm32-wasip1 as the module builds (global 3, `simd128`, fat LTO, one codegen unit) and run in Node 24's WASI, counts the instructions V8's code retires for each body: the count over 20,001 decodes less the count over one, the median of 5 interleaved runs, each run within 3.6% of it. flate2 1.1.11 over zlib-rs ran in the same module at 3. The module's sizes are those of `anon-rpc-tor-wasm` at `02236b14`, the gzip worker's tip, built by `build.sh` with only these two rows changed:

| Body: plain and gzip bytes | Both at `s` | `inflate-decoder` at 3 | Both at 2 | Both at 3 | flate2 |
|---|---:|---:|---:|---:|---:|
| `eth_getBalance`, 60 and 80 | 28,848 | 26,302 | 20,971 | 20,856 | 31,634 |
| `eth_call`, 103 and 71 | 30,167 | 26,948 | 21,708 | 21,906 | 31,394 |
| A batch, 1,028 and 369 | 88,071 | 82,853 | 77,477 | 77,577 | 85,842 |
| A slice of a page, 1,000 and 490 | 91,024 | 84,982 | 79,633 | 79,624 | 91,636 |
| A slice of a page, 4,000 and 968 | 142,144 | 127,842 | 124,253 | 121,942 | 147,507 |
| A block, 18,363 and 8,896 | 1,014,028 | 867,202 | 871,449 | 855,413 | 829,434 |
| Module, raw bytes | 2,197,014 | 2,225,003 | 2,220,525 | 2,227,855 | |
| Module, brotli -q 11 | 721,964 | 724,219 | 724,415 | 723,396 | |

Both at 3 cut a small answer's decode by 28% and a block's by 16%, for 1,432 bytes of brotli, and beat flate2 on every body but the block, which flate2 decodes 3% faster. At `s` the batch lost to flate2 as well. `inflate-decoder` at 3 alone takes more bytes and keeps two thirds of the cost. Level 2 matches 3 within the spread for more bytes. Both build at 3.

`http2` stays at `s` in the module. Through the C ABI, `http2` at 3 left a 1 MiB body within its runs' spread and cut the burst by 1.9%, a share of a native call that a Tor call's cell crypto makes smaller still, and in the module it costs 1,851 bytes of brotli. That burst row is native: the module's HTTP/2 path has no instruction count of its own.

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
