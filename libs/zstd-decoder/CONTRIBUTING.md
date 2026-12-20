# Contributing

## Repository

The repository holds one crate, `zstd-decoder`, at its root, and these helpers:

| Path | Contents |
| --- | --- |
| `src/wild/proofs.rs` | Kani proofs that the four-stream Huffman decode's unchecked loads stay within the frame, and that the chunk copies of the sequences `Wild::sequence` accepts stay within the output and the literals. |
| `src/canary.rs` | The bugs the replay plants and the lenient readings it compares with libzstd, built only with the `fuzz` feature. |
| `bench/` | A benchmark of the decoder against libzstd, in microseconds per frame, and a mode that runs one component a given number of times and reports its peak heap, a crate outside the workspace with its own lockfile. |
| `fuzz/` | The seeded replay and the libFuzzer target `zstd_frames`, a crate outside the workspace with its own lockfile. |

The library's commands are the crate `xtask-lib-zstd-decoder` in `xtask/libs/zstd-decoder`, which `cargo xtask libs zstd-decoder <command>` runs.

## Requirements

`rust-toolchain.toml` pins the toolchain the repository builds, lints and tests with, and rustup installs it on first use. The minimum supported Rust is the `rust-version` in `Cargo.toml`. The benchmark, the fuzz crate and the xtask build libzstd through the `zstd` crate, which needs a C compiler.

## Development commands

```bash
cargo xtask libs zstd-decoder lint              # clippy natively and on wasm32, and rustdoc
cargo xtask libs zstd-decoder test              # the README's samples
cargo xtask libs zstd-decoder replay            # the seeded replay of seeds 1 and 2 against their digests
cargo xtask libs zstd-decoder fuzz [--seconds <n>]  # zstd_frames for 60 s by default
cargo run --release --locked --manifest-path bench/Cargo.toml  # the decode time per frame against libzstd
cargo xtask kani --package zstd-decoder  # the Kani proofs, in about 6 minutes
```

In this repository the gates run these checks, and `cargo xtask gate affected <path>` names the ones an edit reruns. The `fmt`, `clippy`, `nextest` and `libs-alone` gates cover the crate with the rest of the workspace, `libs-lint` runs `cargo xtask libs zstd-decoder lint`, `libs-fuzz-check` lints the fuzz crate and runs `replay`, the release gate `libs-fuzz` runs `fuzz`, and the release gate `kani-zstd-decoder` runs the Kani proofs. `dependency-advisories` runs `cargo xtask dependency audit`, which checks every lockfile in the repository, the library's among them, against the OSV database; the root `dependency-audit.toml` holds the accepted advisories.

## Fuzzing and replay

The checks in `fuzz/src/lib.rs` decode each input with the decoder and with libzstd 1.6.0. A frame both decode must give the same bytes and trailing bytes, also through a `Decoder` kept from the previous frame and over output room filled with other bytes. A frame libzstd refuses must be refused at every length. `ALLOWED` lists each kind of frame that libzstd decodes and the decoder refuses, with its reason. Each check has a reach target, five planted bugs must each be caught where armed, and the comparators pass a self-test first. The replay also runs the frames in `fuzz/src/craft.rs`: those that found the decoder's conformance bugs, which libzstd refuses, and two that pin what the decoder doesn't check, as libzstd doesn't: a match past the window and a checksum. It runs crafted frames at the decoder's bounds too, which generated frames reach seldom or never. Among them are a block of 32,612 sequences, a Huffman tree with codes of 12 bits, four Huffman streams that libzstd reads past their start, literal streams too short for their literals, and a match 4,200,000 bytes back. The replay checks that match against libzstd past its capacity.

The replay generates frames from a seed: libzstd's output at several levels and sizes, mutated, with Huffman literal sections built by hand. `cargo run --release --example replay -- --seed <n> --inputs <n>` in `fuzz/` runs one seed twice, requires both runs to agree, and prints how often each check, allowed difference and planted bug came up. `--digest <hex>` also requires that seed's digest of every result. The target `zstd_frames` runs the same checks on any bytes, after a two-byte length of a frame to decode first. `cargo xtask libs zstd-decoder fuzz` runs it through `cargo-fuzz` (`cargo install cargo-fuzz`) on the pinned toolchain with AddressSanitizer, seeded with frames that libzstd compresses from several shapes and sizes of bytes at several levels. A failing input goes to `target/fuzz/artifacts/zstd_frames/`.

## Changes

Each change that a user of the crate can see gets an entry in the Unreleased section of `CHANGELOG.md`. A change to the decoder keeps the replay and the fuzz target passing. A change to a decoded byte or an error moves the pinned digests in `xtask/libs/zstd-decoder/src/main.rs`; update them in the same commit and say why. A change that adds or widens an `unsafe` block states its safety argument as assertions, and runs the fuzz target under AddressSanitizer and the decoder under Miri.
