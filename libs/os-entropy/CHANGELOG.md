# Changelog

## [Unreleased]

The os-entropy library has no release, and its API might change before 0.1.0.

### Added

- `fill_entropy`, which fills a buffer from `getentropy` on macOS, `SecRandomCopyBytes` on Apple's other systems, the `getrandom` system call on Linux and Android with `/dev/urandom` behind it, and `ProcessPrng` on Windows, through the crate's own declarations.
- `EntropyError`, with `Display` and `std::error::Error`, and `MAX_ENTROPY_CALLS`.
- `install_host_entropy` on `wasm32-unknown-unknown`, where `fill_entropy` draws from the host's installed `crypto.getRandomValues`.

### Changed

- **Security:** on Linux and Android, when the `getrandom` system call is missing (a kernel before 3.17) or a seccomp filter refuses it, the fallback now waits until `poll` reports `/dev/random` readable before it reads `/dev/urandom`. It read `/dev/urandom` at once, which before the kernel has seeded its pool, early in boot or in a fresh virtual machine, gives bytes from an unseeded pool. A wait that fails returns `EntropyError::Failed`, and one that signals interrupt `MAX_ENTROPY_CALLS` times returns `EntropyError::Exhausted`.

- The Kani proofs build and run on a Linux host. Under Kani, `fill_entropy` takes the `getentropy` fill on every host. On Linux it named the Linux fill, which Kani builds leave out, so the crate didn't compile.
- On Linux and Android, the fallback to `/dev/urandom` fills the whole buffer again and makes at most `MAX_ENTROPY_CALLS` reads. It retried an interrupted read without a bound.
