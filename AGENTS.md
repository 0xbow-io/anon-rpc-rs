# Repository agent guide

`SPEC.md` is the contract that every host follows. Each crate's README has its design, its other checks and how to hunt fresh seeds.

## Commands

| Check | Command |
| --- | --- |
| One crate | `cargo clippy -p <crate> --all-targets` and `cargo test -p <crate> --locked` |
| Repository rules | `cargo xtask hygiene` |
| Generated files | `cargo xtask generate --check`; without `--check` it rewrites them |
| Client simulation | `cargo test -p anon-rpc --features test-route,sim --test sim` |
| HTTP/2 simulation | `cargo test --manifest-path crates/anon-rpc/interop/Cargo.toml --locked --features sim --test http2` |
| Tor client simulation | `cargo test -p anon-rpc-tor-native --features sim --test sim` |
| Browser worker simulation | `cargo test --release -p anon-rpc-tor-wasm --features sim --test seeds` |
| Lean proofs of one library | its `lean/check.sh` |
| Kani proofs of one crate | `cargo kani` in the crate's directory |
| Fuzz target | `cargo +nightly fuzz run <target>` beside the crate's `fuzz` directory |

While you work, run the checks that cover your change. Run the full suites once, on the final commit. `.github/workflows/ci.yml` has the commands for the Node, Kotlin, Flutter and JavaScript packages.

## Gotchas

- The root `Cargo.lock` names no third-party crate, and CI fails if it does. Code that needs one, such as a bench, a fuzz target or a comparison with Arti, goes in a side workspace with its own lockfile. `cargo test --workspace` skips those, and a new dependency between first-party crates makes their lockfiles stale. `cargo xtask generate` refreshes them, and CI fails on a stale one.
- A new crate needs an entry in `SHIPPED_CRATES` in `xtask/src/hygiene/scope.rs`, or in `TOOLING` in `xtask/src/hygiene/coverage.rs` with its reason.
- A Rust change in a crate that has a `lean/` directory needs `lean/check.sh --regen` and the repaired proofs in the same change, even when it only moves a line. Aeneas doesn't translate iterator chains, slice patterns or an early return inside a loop.
- Run Lake only through `lean/harness/check.sh`. Lake runs git in its package directories, and an inherited `GIT_DIR` points it at this repository. The extractions of the SIMD kernels match the committed files only on an aarch64 host.
- `cargo xtask generate` needs `bun install` in `impl/`.
- CI uses only GitHub's own actions. Other tools come from `tools/ci/install.mjs`, which checks each download against the SHA-256 in `tools/ci/downloads.json`, so a version bump changes the URLs and hashes there too.
- The release installs `impl/` with `--production`, so a package that a harness build needs goes in `dependencies` in `impl/package.json`.

## Testing

Don't write unit tests. Test behavior with simulation seeds through the public API, because a seed checks whole operations under the interleavings and faults that the simulator draws. The other accepted checks are known-answer vectors, fuzz targets, Lean and Kani proofs, marshalling tests for the C ABI and N-API, and the live bootstrap gates.

Every bug fix adds a check that failed before the fix.

## Design rules

- **Dependencies:** everything in the release trees of the published crates is first-party. The exceptions are the adapters for third-party APIs (`anon-rpc-alloy`, `anon-rpc-tower`, `anon-rpc-okhttp` and `anon_rpc_rs_http`), `kotlinx-coroutines` in the Kotlin library, and `hooks` and `code_assets` in the Flutter package.
- **Tor policy:** Arti decides how the Tor client behaves. When the client has to differ, give the reason in the README of that module under `crates/anon-rpc-tor/src/`, and excuse exactly that case in the fuzz target.
- **Seams:** `crates/anon-rpc-tor` takes time, randomness, socket events and storage results from its driver, which carries out its I/O. The seeds replay only through that seam.
- **State** has one owner behind a bounded mailbox. A lock needs an OS or FFI boundary that forces it.
- **Bounds:** every loop, queue, retry and buffer has a named bound and a typed error at the bound. Check a length that a peer sent against the bytes in hand before you allocate from it.
- **Errors:** bad input from a relay, a server, a host or a user is a typed error. `assert!` is for invariants and stays on in release; put an expensive one behind the `sim` or `fuzz` feature.
- **Comments:** Rust code has none except safety comments, `// Bound:` and markers that a tool reads. Put a fact in a name, a type or an assertion, and a rationale in the README for that code.
- **Hygiene:** `cargo xtask hygiene` enforces the rules above that a tool can check, and functions of at most 70 lines, no recursion, and `#[expect(<lint>, reason = "...")]` in place of `#[allow]`. Fix a finding rather than add an allowlist row.
- **Release profile:** change an `opt-level` row in the root `Cargo.toml` together with its measurement in `docs/release-profile.md`.

## Git

- Sign every commit. The repository's git config signs with SSH.
- Pushing, opening or merging a pull request, publishing, releasing and deploying a specifier onchain need the owner's approval.
- Don't run `git stash`, whose stack every worktree shares, and don't export `GIT_*`, `CARGO_TARGET_DIR` or `CARGO_PROFILE_DEV_DEBUG`.
