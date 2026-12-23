# sha1-digest

SHA-1 ([FIPS 180-4](https://csrc.nist.gov/pubs/fips/180-4/upd1/final), section 6.1), `no_std`, on the stack alone, with no dependencies. The package is `sha1-digest` and the library is `sha1`. The Tor client in `crates/anon-rpc-tor` uses it for the running digests of tor1 relay cells and for identity fingerprints.

SHA-1 is broken for collision resistance. Tor's relay protocol still requires it, and this crate exists for that protocol alone.

This implementation is unaudited. Get an external audit before you use it in production.

## Use

`sha1` hashes a whole message. `Sha1` hashes a message that arrives in pieces: `update` takes each piece, and `finalize` returns the 20-byte digest.

```rust
use sha1::{DIGEST_LEN, Sha1, sha1};

let digest: [u8; DIGEST_LEN] = sha1(b"abc");
assert_eq!(digest[..4], [0xa9, 0x99, 0x3e, 0x36]);

let mut hash = Sha1::new();
hash.update(b"a");
hash.update(b"bc");
assert_eq!(hash.finalize(), digest);
```

`BLOCK_LEN` is 64 and `DIGEST_LEN` is 20. `Sha1` is `Clone`, so a caller can keep a running digest and finalize a copy, as tor1 does for each relay cell. `Sha1::new` is a `const fn`, and `Sha1::default` calls it.

## Features

- `std`, on by default, detects the FEAT_SHA1 and FEAT_AES instructions at run time on an aarch64 build that doesn't enable both. Rust names FEAT_SHA1 with FEAT_SHA256 as the `sha2` target feature, and the kernel needs `aes` too, for its 128-bit moves between integers and vector registers. Without `std`, the crate uses the kernel only when the build enables `sha2` and `aes`.
- `fuzz` adds `Sha1::new_portable`, a hasher that never uses the kernel, for the differential in `fuzz/`.

## Implementation

The portable code follows section 6.1.2. It loads the block as 16 big-endian words and expands them to the 80-word schedule. It then runs the four groups of 20 rounds and adds the working variables to the hash value. `rounds::<PART>` runs one group, with the function and constant of section 4.1.1 and 4.2.1 picked by `PART` at compile time.

On aarch64 with NEON, `src/aarch64.rs` compresses with the FEAT_SHA1 instructions (`SHA1C`, `SHA1P`, `SHA1M`, `SHA1H`, `SHA1SU0` and `SHA1SU1`) when the CPU has them and FEAT_AES. Every other target, and an aarch64 CPU without them, uses the portable code. The kernel reads each 16 bytes of a block as one little-endian 128-bit integer and moves it to a vector register. It then reverses the bytes of each 32-bit lane, and LLVM compiles the two steps to one vector load and a byte reversal. It builds the first four words of the hash value as one 128-bit integer the same way. It returns at once when it has no block, so an `update` shorter than a block skips the kernel's setup. It read the block as 16 big-endian words in general-purpose registers before, which took 4% more instructions over 1 MiB.

`Sha1` keeps the message length as two 32-bit words, low first, and takes the number of bytes in its buffer from the length. The buffer holds zeros past those bytes. So `finalize` writes the `0x80` byte and the length into the buffer in place and compresses it. When the length doesn't fit, it compresses the buffer and then a block of zeros that ends with the length.

The schedule XORs its four words oldest first, `W[t-16] ^ W[t-14] ^ W[t-8] ^ W[t-3]`, and section 6.1.2 lists them newest first. Both orders give the same word. The oldest-first order measured faster than newest-first on an aarch64 Mac, natively, and no slower in an x86_64 build run there under Rosetta 2. `Sha1.xor_rev` in the Lean proofs equates the two orders.

## Verification

- `lean/` holds a specification of SHA-1 in Lean, written from FIPS 180-4 sections 4.1.1, 4.2.1, 5.3.1 and 6.1. It takes the bit strings, padding (section 5.1.1) and parsing (section 5.2.1) from the SHA-2 specification in `libs/sha2/lean`. `lean/check.sh` extracts the portable code, `update`, `finalize` and `sha1` to Lean with Charon and Aeneas, checks that the committed extraction matches the source, and compiles the proofs against the specification:
  - `Sha1.portable_spec` proves that `portable` computes section 6.1.2's compression of one block, and `Sha1.portable_bytes_spec` states the same on the bytes of the hash value and the block.
  - `Sha1.compress_portable_spec` proves that the portable path compresses every block of a slice in turn.
  - `Sha1.update_spec` proves that `update` keeps the hash value of the whole blocks absorbed, the bytes past them in the buffer with zeros after them, and the length modulo 2^64. `Sha1.finalize_spec` proves that `finalize` writes section 5.1.1's padding into the buffer, compresses the last one or two blocks and writes the hash value big-endian. `Sha1.sha1_spec` proves that `sha1` returns the specification's SHA-1 of its input.
  - The proofs show too that every index and slice in these functions stays in bounds and no arithmetic overflows. Each `#[expect(clippy::indexing_slicing)]` in `src/lib.rs` names the theorem that covers it.
  - `Sha1/Audit.lean` checks that every declaration rests on Lean's three standard axioms alone, and `axioms.expected` lists the headline theorems.
- The FEAT_SHA1 kernel is outside the extraction: Aeneas has no model of its intrinsics. The proofs model it as an opaque function and the CPU check as an opaque flag. `Sha1.compress_spec`, `update_spec`, `finalize_spec` and `sha1_spec` hold for any CPU under the hypothesis `KernelOk`, which says that the kernel computes the specification's compression whenever the CPU has FEAT_SHA1. The fuzz differential and the known answers check the kernel instead.
- The vector runner in `lean/Sha1Vectors.lean` evaluates the specification on `lean/vectors`. These hold FIPS 180's "abc", 448-bit and million-byte examples, the hash value after each block of the first two, and messages at the padding boundaries. It also reads NIST's CAVP response files in `crates/sha1/tests/data`: the short and long messages and the 100 checkpoints of the Monte Carlo test. `lean/check.sh` runs it after the proofs.
- `crates/sha1/tests/shavs.rs` runs the same CAVP files through `sha1`, so on an aarch64 Mac it checks the kernel. On a host without FEAT_SHA1, such as x86_64, the same test runs the portable code.
- `fuzz/` compares the kernel, the portable code and the oracle, RustCrypto's `sha1` 0.11.0, which Arti 0.49 hashes relay cells with. Each input splits its message into up to 8 pieces for `update`. The committed seeds are in `fuzz/corpus/differential`.
- `src/proofs.rs` holds a Kani harness for the kernel's `unsafe` block. It runs `aarch64::compress` on any state and up to two blocks of any bytes. No call panics or reads out of bounds, whatever the instructions return. The harness replaces each SHA-1 intrinsic and `vaddq_u32` with a stub that returns any value. Those values reach only registers and the state, and no address or branch depends on them.

Run the checks from the repository root:

```sh
cargo test -p sha1-digest
cargo clippy -p sha1-digest --all-targets -- -D warnings
cargo clippy -p sha1-digest --all-targets --features fuzz -- -D warnings
bash libs/sha1/lean/check.sh
(cd libs/sha1 && cargo +nightly fuzz run --fuzz-dir fuzz differential fuzz/corpus/differential -- -runs=0)
(cd libs/sha1 && cargo +nightly fuzz run --fuzz-dir fuzz differential)
(cd libs/sha1/crates/sha1 && cargo kani -Z stubbing --harness compress_stays_in_bounds)
```

The first fuzz command replays the committed seeds; the second runs libFuzzer from them. The Kani harness needs an aarch64 host.

## Benchmarks

`bench/` counts the instructions retired and cycles of `sha1` against RustCrypto's `sha1` 0.11.0, which Arti 0.49 hashes relay cells with, under `/usr/bin/time -l` on macOS. `measure` runs each case with zero and with `N` iterations, divides the difference by `N`, and keeps the least of the repetitions. `digest-N` hashes an `N`-byte message, and `cell` feeds a 509-byte relay cell to a running hasher and finalizes a clone of it, as Tor's relay crypto does for each cell. The benchmark is a workspace of its own, so the oracle stays out of the repository's lockfile:

```sh
cargo build --release --manifest-path libs/sha1/bench/Cargo.toml
libs/sha1/bench/target/release/measure
```

On an Apple M5 Max on 2026-12-20, at load averages of 15 to 17, the least of nine runs took:

| Operation | `sha1-digest` before | `sha1-digest` | `sha1` 0.11.0 |
| --- | ---: | ---: | ---: |
| 20 bytes | 369 instructions, 92 cycles | 208 instructions, 80 cycles | 225 instructions, 80 cycles |
| 64 bytes | 388 instructions, 162 cycles | 302 instructions, 159 cycles | 337 instructions, 159 cycles |
| 509 bytes | 1,263 instructions, 794 cycles | 1,086 instructions, 780 cycles | 1,093 instructions, 791 cycles |
| 1 MiB | 1,770,467 instructions, 1,458,723 cycles | 1,738,199 instructions, 1,460,000 cycles | 1,737,656 instructions, 1,455,767 cycles |
| A cell into a running hasher | 1,315 instructions, 818 cycles | 1,119 instructions, 822 cycles | 1,157 instructions, 822 cycles |

A `Sha1` is 92 bytes, against 96 for RustCrypto's, and 104 before. `sha1-digest` retires fewer instructions than `sha1` 0.11.0 from 20 to 509 bytes and on a cell. The cycles tie at 20 and 64 bytes, on a cell and over 1 MiB, within the noise of the loaded machine. Both crates wait there on the chain of `SHA1C`, `SHA1P` and `SHA1M` instructions. Each block runs 20 of them, each on the result of the one before, so a block takes about 80 cycles whatever runs beside it. The in-place `finalize`, the 128-bit loads and the skipped kernel setup made the gain. Building the final block in vector registers won a cell's cycles in one run, but it cost 20 to 30 instructions and lost the cycles in the next runs, so the buffer stays in memory.

## Safety

The crate denies `unsafe` code, `unsafe_op_in_unsafe_fn`, `clippy::missing_safety_doc`, `clippy::multiple_unsafe_ops_per_block` and `clippy::undocumented_unsafe_blocks`. One module, `aarch64`, allows `unsafe` behind a safe API and builds only for aarch64 with NEON. Its one `unsafe` block calls the kernel after the build enables the instructions or the CPU reports them, and carries a `// SAFETY:` comment. The kernel reads memory through references alone. The portable code is safe Rust.

## Origin

The crate comes from the privacy-pools relayer's `crates/crypto` (`sha1.rs`). The portable code began as the relayer's, and its loops are indexed `while` loops, which Charon and Aeneas can extract. The FEAT_SHA1 kernel, the Kani harness and the Lean proofs are first-party.

The crate builds with Rust 1.94.1 and later.

## License

MIT or Apache-2.0, at your option.
