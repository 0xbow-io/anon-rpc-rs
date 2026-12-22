# os-entropy

os-entropy fills a buffer with secure random bytes from the operating system's CSPRNG. It has no dependencies: it declares each system's entropy call itself, as the system's headers declare it, and keeps every `unsafe` crossing in one module, `src/sys`.

`provisional-os-entropy` is a provisional package name. Dependents name the crate `os-entropy` through `package =`, and its library name is `os_entropy`, so the final name changes only manifests.

```rust
let mut seed = [0_u8; 32];
os_entropy::fill_entropy(&mut seed).expect("the operating system's CSPRNG");
```

## Sources

`fill_entropy` calls one source per target:

| Target | Call |
| --- | --- |
| macOS | `getentropy`, at most 256 bytes a call (`sys/random.h`) |
| iOS and Apple's other systems | `SecRandomCopyBytes` with the default generator, because the iOS SDK has no public `getentropy` |
| Linux and Android | the `getrandom` system call through `syscall`, because Android's libc has the `getrandom` wrapper only from API 28 and the Kotlin package supports API 23; with no flags, so it reads the urandom pool and waits only until the kernel has seeded it; when the kernel predates 3.17 (an Android 7 device can run 3.10) or a seccomp filter refuses the call, `/dev/urandom`, once `poll` reports `/dev/random` readable |
| Windows | `ProcessPrng` from `bcryptprimitives.dll`, which every Windows 10 process has and which never fails |
| `wasm32-unknown-unknown` | the host's `crypto.getRandomValues`, which its JavaScript glue installs with `install_host_entropy`, in chunks of at most 65,536 bytes (W3C Web Cryptography API, section 10.1.1) |

Every other target returns `EntropyError::Unsupported`, as does `wasm32-unknown-unknown` before the host installs a source. The first installation stays, so a later call can't replace the source that a running prover draws from.

`src/sys` takes each number and type from the system's headers: the `getrandom` system call numbers from `asm/unistd.h` for each architecture, the error numbers from `asm-generic/errno-base.h` and `asm-generic/errno.h`, `POLLIN` from `asm-generic/poll.h`, and `struct pollfd` and `nfds_t` from `poll.h`. Bionic declares `nfds_t` as `unsigned int`, and glibc and musl as `unsigned long`.

## Errors and bounds

`fill_entropy` returns `EntropyError::Failed` with the system's error number when a call fails, and with 0 when the system gives no number or claims more bytes than it was asked for. On an error, the buffer holds nothing to use.

On Linux and Android a call can write fewer bytes than it was asked for, so the fill repeats it, at most `MAX_ENTROPY_CALLS` (64) times, and then returns `EntropyError::Exhausted`. A call answers short when a signal interrupts a fill larger than 256 bytes, or at 33,554,431 bytes, the most the kernel gives one call. A fill of more than 2 GiB returns `Exhausted` for that reason, and a smaller one only when signals starve it.

`/dev/urandom` answers even before the kernel has seeded its pool, so the fallback first waits, with no time limit, until `poll` reports `/dev/random` readable, which it is once the pool is seeded. Only then does it read the whole buffer again from `/dev/urandom`, under the same bound. A wait that signals interrupt `MAX_ENTROPY_CALLS` times returns `Exhausted`, and a failed `poll` returns `Failed`: a pool that never reports seeded is an error, never a read. An interrupted poll, an `EAGAIN`, which POSIX lets `poll` answer, and an empty answer each count toward the bound. A poll that reports `/dev/random` ready without data (`POLLERR`, `POLLHUP` or `POLLNVAL`) returns `Failed(0)`.

## Assurance

- **Kani proofs.** `src/proofs.rs` runs every `unsafe` block of every platform against models of the systems' functions. Each model writes an arbitrary byte at an arbitrary place of the buffer it was given and answers any value, so the proofs show that the buffer is writable whatever the system answers, for buffers of up to 513 bytes. The model of `poll` reads the one entry it is given and writes its answer. Four more harnesses check the fill loops, at buffers of up to 7 bytes and 4 calls: a fill that returns `Ok` holds every byte the system wrote, in order, and no loop passes its bound; the wait for the seeded pool ends `Ok` only on a poll that answered readable; and the fallback opens `/dev/urandom` only after that answer, within `MAX_ENTROPY_CALLS` polls. Another checks the web's fill: before the glue installs the host's source it is `Unsupported`, and it is `Ok` only when `crypto.getRandomValues` answered. `cargo kani -p provisional-os-entropy` runs them on a macOS or a Linux host. Under Kani, `fill_entropy` calls the `getentropy` fill on every host, because the proofs reach each platform's functions directly. The models assume that each declaration matches the system's function.
- **Lean proofs.** `lean/` holds the fill loops of `src/policy.rs` as Charon and Aeneas extract them, with proofs for every buffer length and every answer the system gives. Each system call is an opaque function. The proofs assume only that it returns an answer and hands back a buffer of the length it was given, and Kani's harnesses check the declarations against that. The proofs show:
  - `chunked`, the loop of macOS and the web, gives each call the next chunk, of 1 to 256 or 1 to 65,536 bytes. The fill is `Ok` only when every call answered `Ok`, and the buffer then holds their outputs in order. The first call that fails ends the fill with its code.
  - `until_full`, the loop of Linux and Android, keeps only the bytes each call claims and retries `EINTR`. It fails on a count larger than the buffer or on any other code, and makes at most `MAX_ENTROPY_CALLS` calls. The fill is `Ok` only when no byte is left.
  - `with_fallback` reaches `/dev/urandom` only when `getrandom` answers `ENOSYS` or `EPERM`, and opens it only after the fill opened `/dev/random` and one of its own polls of that handle answered that the pool is seeded. A wait whose polls never answer that leaves the buffer as it was and returns an error.
  - Every loop returns.

  For Aeneas to extract them, the loops index the buffer instead of iterating it, and take each system call as a trait instead of a closure. They also slice the rest of the buffer with a `Range`, because Aeneas models `get_mut` on a `RangeFrom` as writing the suffix back in the wrong place. `chunked_spec` and `until_full_spec` show that the loops' out-of-range branches are never taken.

  The axiom audit allows only Lean's three standard axioms. The `os-entropy-lean` gate runs `lean/check.sh`.
- **Replay with injected failures.** The workspace in `fuzz/` runs the loops of macOS, the web, and Linux and Android against a system that fails, answers short, claims too many bytes, is interrupted, refuses the call or has no fallback device. On Linux it also injects a `/dev/random` that can't be opened, a wait for the seeded pool that fails, returns empty or is interrupted past its bound. A separate model computes each result, each call's length, the polls and the bytes. Eight planted bugs, among them a short answer taken for a full one, a failure ignored and a fallback that reads `/dev/urandom` without waiting for the seeded pool, must each be caught. The replay fails when a class or canary comes up less often than chance allows. The rarest class, a Linux fill whose `/dev/urandom` fallback exhausts its calls, comes up on 3,647 of 4,000,000 inputs of seed 7. The replay takes its rate as 8.5e-4, four standard deviations below that measured rate, and requires at least the count that a class of that rate falls below on only one seed in a million, and at least one. Its digest is 64-bit FNV-1a, which compares two runs of one seed and isn't a cryptographic hash. To replay 20,000 inputs from each of two seeds against the committed digests, run:

  ```sh
  cargo run --release --locked --manifest-path libs/os-entropy/fuzz/Cargo.toml --example replay -- --seed 1 --digest a4e5518d69032f24
  cargo run --release --locked --manifest-path libs/os-entropy/fuzz/Cargo.toml --example replay -- --seed 2 --digest db3fbe6f66a90dc8
  ```

- **Calls into the real system.** `src/vectors.rs` fills buffers of 0 to 1 MiB, across the 256-byte chunk and the short-read boundaries, starting from both a zeroed and a 0xFF buffer. It checks that every 16-byte window of each fill was written and that two fills differ. `cargo test --locked -p provisional-os-entropy` runs them.
- **A wiring check on each device.** `examples/sanity.rs` draws 4 MiB in fills of 1 byte to 65,537 bytes, across both chunk limits. It fails on a constant fill, on a chi-square of the byte counts outside six standard deviations, or on a repeat among 1,000 32-byte draws. Its last line prints the first draw's 8 bytes, so two runs show that two processes drew different bytes. Run it with `cargo run --release --example sanity`. On the web, build it for `wasm32-unknown-unknown` and run `node examples/sanity.mjs <sanity.wasm>`, or call that file's `run` in a browser. It catches a source that was not called, answers constant or repeated bytes, or wrote part of a buffer. It can't tell a weak generator from a strong one.

The bytes themselves are random, so no differential compares them with another library's.

## Performance

`bench/` counts the instructions of one fill on an Apple M5 Max, the kernel's part included, beside getrandom 0.4.4, the crate that os-entropy replaces. The lengths are a field element's seed, a Groth16 proof's two wide scalars, the 256-byte limit of `getentropy` and one byte more, and a long buffer. Each case runs the bench again under `/usr/bin/time -l` with zero fills and with many, so setup and process start cancel. It keeps the smallest of the repetitions, because other load on the machine only adds. The bench runs only on macOS, where `/usr/bin/time -l` reports the hardware counters:

| Bytes | os-entropy | getrandom |
| ---: | ---: | ---: |
| 32 | 7,180 | 2,073 |
| 128 | 7,387 | 2,258 |
| 256 | 8,204 | 2,908 |
| 4,096 | 131,123 | 22,666 |

getrandom calls `CCRandomGenerateBytes` on macOS, a generator that CommonCrypto keeps in the process. os-entropy makes the `getentropy` system call for each 256 bytes, so it keeps no generator state in the process.

This implementation is unaudited. Get an external audit before you use it in production.

## License

MIT OR Apache-2.0.
