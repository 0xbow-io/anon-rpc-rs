# Contributing

## Repository

The library is one crate, `zstd-decoder`, in `libs/zstd-decoder`, with these helpers:

| Path | Contents |
| --- | --- |
| `src/wild/proofs.rs` | Kani proofs that the four-stream Huffman decode's unchecked loads stay within the frame, and that the chunk copies of the sequences `Wild::sequence` accepts stay within the output and the literals. |
| `src/canary.rs` | The bugs the replay plants and the lenient readings it compares with libzstd, built only with the `fuzz` feature. |
| `bench/` | A benchmark of the decoder against libzstd, in microseconds per frame, and a mode that runs one component a given number of times and reports its peak heap, a crate outside the workspace with its own lockfile. |
| `fuzz/` | The seeded replay and the libFuzzer target `zstd_frames`, a crate outside the workspace with its own lockfile. |

## Requirements

`rust-toolchain.toml` pins the toolchain the repository builds, lints and tests with, and rustup installs it on first use. The minimum supported Rust is the `rust-version` in `Cargo.toml`. The benchmark and the fuzz crate build libzstd through the `zstd` crate, which needs a C compiler.

## Development commands

Run these from the repository root. They test the README's samples, replay seeds 1 and 2 against their digests, fuzz `zstd_frames` for 60 seconds, time the decoder per frame against libzstd, and run the Kani proofs:

```bash
cargo test --locked -p zstd-decoder --doc
cargo run --release --locked --manifest-path libs/zstd-decoder/fuzz/Cargo.toml --example replay -- --seed 1 --inputs 20000 --digest 3fc56021ca854510
cargo run --release --locked --manifest-path libs/zstd-decoder/fuzz/Cargo.toml --example replay -- --seed 2 --inputs 20000 --digest a0b9528a50916731
RUSTC_BOOTSTRAP=1 cargo fuzz run --fuzz-dir libs/zstd-decoder/fuzz zstd_frames -- -max_total_time=60
cargo run --release --locked --manifest-path libs/zstd-decoder/bench/Cargo.toml
cargo kani -p zstd-decoder
```

## Fuzzing and replay

The checks in `fuzz/src/lib.rs` decode each input with the decoder and with libzstd 1.6.0. A frame both decode must give the same bytes and trailing bytes, also through a `Decoder` kept from the previous frame and over output room filled with other bytes. A frame libzstd refuses must be refused at every length. `ALLOWED` lists each kind of frame that libzstd decodes and the decoder refuses, with its reason. Each check has a reach target, five planted bugs must each be caught where armed, and the comparators pass a self-test first. The replay also runs the frames in `fuzz/src/craft.rs`: those that found the decoder's conformance bugs, which libzstd refuses, and two that pin what the decoder doesn't check, as libzstd doesn't: a match past the window and a checksum. It runs crafted frames at the decoder's bounds too, which generated frames reach seldom or never. Among them are a block of 32,612 sequences, a Huffman tree with codes of 12 bits, four Huffman streams that libzstd reads past their start, literal streams too short for their literals, and a match 4,200,000 bytes back. The replay checks that match against libzstd past its capacity.

The replay generates frames from a seed: libzstd's output at several levels and sizes, mutated, with Huffman literal sections built by hand. `cargo run --release --example replay -- --seed <n> --inputs <n>` in `fuzz/` runs one seed twice, requires both runs to agree, and prints how often each check, allowed difference and planted bug came up. `--digest <hex>` also requires that seed's digest of every result. The target `zstd_frames` runs the same checks on any bytes, after a two-byte length of a frame to decode first. The `cargo fuzz` command above runs it through `cargo-fuzz` (`cargo install cargo-fuzz`) on the pinned toolchain with AddressSanitizer, seeded with frames that libzstd compresses from several shapes and sizes of bytes at several levels. A failing input goes to `libs/zstd-decoder/fuzz/artifacts/zstd_frames/`.

## Changes

Each change that a user of the crate can see gets an entry in the Unreleased section of `CHANGELOG.md`. A change to the decoder keeps the replay and the fuzz target passing. A change to a decoded byte or an error moves the pinned digests in the replay commands above; update them in the same commit and say why. A change that adds or widens an `unsafe` block states its safety argument as assertions, and runs the fuzz target under AddressSanitizer and the decoder under Miri.
