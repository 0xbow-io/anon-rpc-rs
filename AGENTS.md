# Repository agent guide

anon-rpc-rs sends RPC requests over Tor from sandboxed, hash-pinned workers. `crates/` holds the native host, the Tor client and the language bindings, and `libs/` the first-party libraries they use. `impl/` holds the JavaScript harnesses, the browser Tor worker and the site. `SPEC.md` is the contract that every host follows.

## Commands

| Check | Command |
| --- | --- |
| One crate | `cargo clippy -p <crate> --all-targets` and `cargo test -p <crate> --locked` |
| Repository rules | `cargo xtask hygiene` |
| Generated files | `cargo xtask generate --check`; without `--check` it rewrites them |
| Client simulation | `cargo test -p anon-rpc --features test-route,sim --test sim` |
| HTTP/2 simulation | `cargo test --manifest-path crates/anon-rpc/interop/Cargo.toml --locked --features sim --test http2` |
| Tor client simulation | `cargo test -p anon-rpc-tor-native --features sim --test sim` |
| Browser worker simulation | `cargo test -p anon-rpc-tor-wasm --features sim --test seeds` |
| Lean proofs of one library | its `lean/check.sh`; `git ls-files '*check.sh'` lists them all |
| Kani proofs of one crate | `cargo kani` in the crate's directory |
| Fuzz target | `cargo +nightly fuzz run <target>` beside the crate's `fuzz` directory |

While you work, run the checks that cover your change. Run the full suites once, on the final commit. `.github/workflows/ci.yml` has the commands for the Node, Kotlin, Flutter and JavaScript packages, and each crate's README has its other checks and how to hunt fresh seeds.

## Gotchas

- The root workspace resolves no third-party crate, and CI fails if its `Cargo.lock` names one. Code that needs one, such as a bench, a fuzz target or a comparison with Arti or hyper, goes in a side workspace with its own `Cargo.lock`. `git ls-files '*Cargo.lock'` lists them.
- `cargo test --workspace` skips the side workspaces, and a new dependency between first-party crates makes their lockfiles stale. Refresh each one that depends on the crate you changed.
- A new crate needs an entry in `SHIPPED_CRATES` in `xtask/src/hygiene/scope.rs`, or in `TOOLING` in `xtask/src/hygiene/coverage.rs` with its reason.
- `cargo xtask generate` needs `bun install` in `impl/` and the cargo-about version in `xtask/src/notices.rs`.
- The release installs `impl/` with `--production`. A package that a harness build needs goes in `dependencies` in `impl/package.json`, and a test-only package in `devDependencies`. `impl/site` and `impl/third_party/kpstreams-server` have their own installs.
- Lake runs git in its package directories, so an inherited `GIT_DIR` points it at this repository. Run Lake through `lean/harness/check.sh`, which unsets git's variables.
- The Lean extractions of the SIMD kernels match the committed files only on an aarch64 host.

## Testing

Don't write unit tests. Test behavior with simulation seeds through the public API, because a seed checks whole operations under the interleavings and faults that the simulator draws. The other accepted checks are known-answer vectors, fuzz targets, Lean and Kani proofs, marshalling tests for the C ABI and N-API, and the live bootstrap gates.

Every bug fix adds a check that failed before the fix.

## Design rules

- **Dependencies:** everything in the release trees of the published crates is first-party. The exceptions are the adapters for third-party APIs (`anon-rpc-alloy`, `anon-rpc-tower`, `anon-rpc-okhttp` and `anon_rpc_rs_http`), `kotlinx-coroutines` in the Kotlin library, and `ffi`, `hooks` and `code_assets` in the Flutter package. Tests, benches and fuzz targets can use third-party crates as oracles and competitors.
- **Tor policy:** Arti decides how the Tor client behaves. When the client has to differ, give the reason in the README of that module under `crates/anon-rpc-tor/src/`, and excuse exactly that case in the fuzz target.
- **Seams:** `crates/anon-rpc-tor` takes time, randomness, socket events and storage results from its driver, `crates/anon-rpc-tor-native`, which also carries out its I/O. Keep it that way, because the seeds replay only through that seam.
- **State** has one owner behind a bounded mailbox. A lock needs an OS or FFI boundary that forces it, and an allowlist row that names the boundary.
- **Bounds:** every loop, queue, retry and buffer has a named bound and a typed error at the bound. Check a length that a peer sent against the bytes in hand before you allocate from it.
- **Errors:** bad input from a relay, a server, a host or a user is a typed error. `assert!` is for invariants and stays on in release; put an expensive one behind the `sim` or `fuzz` feature.
- **Rust comments:** only `// SAFETY:`, `# Safety` sections, `// Bound:` and markers that a tool reads. Put a fact in a name, a type or an assertion, and a rationale in the README for that code, in the same commit.
- `cargo xtask hygiene` also enforces functions of at most 70 lines, no recursion, and lint suppression only with `#[expect(<lint>, reason = "...")]`. `xtask/README.md` describes each check. Fix a finding rather than add an allowlist row.
- **Release profile:** `opt-level` is set per crate in the root `Cargo.toml`. Change a row together with its measurement in `docs/release-profile.md`.

## Git

- Sign every commit. The repository's git config signs with SSH.
- Don't run `git stash`, and don't export `GIT_*`, `CARGO_TARGET_DIR` or `CARGO_PROFILE_DEV_DEBUG`.
- Pushing, opening or merging a pull request, publishing, releasing and deploying a specifier onchain need the owner's approval.
