# Repository agent guide

## Commands

- `cargo clippy -p <crate> --all-targets` and `cargo test -p <crate> --locked` check one crate. Run only the checks for the crate you change while planned work remains, and the full validation once, on the final commit.
- `cargo xtask hygiene` runs the static checks on the Rust code: comments, loop bounds, function length, recursion, debug assertions, lint suppressions, lint tables and crate-root lints, copies of code with one home, and locks. It also fails on a crate listed neither in `SHIPPED_CRATES` in `xtask/src/hygiene/scope.rs` nor in `TOOL_CRATES` in the same file, so add a new crate to one of them. `xtask/README.md` describes each check and the allowlist, which only shrinks.
- Each library under `libs/` keeps its own checks: `libs/<lib>/lean/check.sh` and `libs/<lib>/crates/<crate>/lean/check.sh` run its Lean specification and proofs through `lean/harness/check.sh`, and `libs/<lib>/fuzz` is a separate cargo workspace for `cargo +nightly fuzz run <target>`.
- `crates/anon-rpc-tor/fuzz` runs the Tor client's parsers beside Arti 0.49's: `cargo +nightly fuzz run link`.
- The simulation seeds run with their crate's `sim` feature: `cargo test -p anon-rpc-tor-native --features sim --test sim` and `cargo test -p anon-rpc --features test-route,sim --test sim`. `cargo test -p anon-rpc-tor-sim` runs the simulated Tor network's seeds. The Arti differentials run in `crates/anon-rpc-tor-sim/arti`, whose `kind-vectors` binary also writes the Arti error-kind vectors that `crates/anon-rpc-tor/tests/kind_kat.rs` reads. `SIM_TRACE`, `SIM_FROM`, `SIM_COUNT` and `SIM_SHRINK` drive a hunt, as `crates/anon-rpc-tor-native/README.md` shows.
- `cargo kani` in a crate's directory runs the Kani proofs in its `proofs.rs` modules, such as `crates/anon-rpc-c-abi` and `libs/poll-loop/crates/poll-loop`.
- The root workspace resolves no third-party crate, and CI fails when its `Cargo.lock` names a registry package. A check that needs a third-party crate runs in a side workspace with its own `Cargo.lock`: `cargo test --manifest-path <dir>/Cargo.toml --locked`. The side workspaces are each library's `fuzz` and `bench`, `xtask/fuzz`, the adapters `crates/anon-rpc-alloy` and `crates/anon-rpc-tower`, `crates/anon-rpc/interop` (the worker against hyper and rustls peers), `crates/anon-rpc/bench`, `crates/anon-rpc-tor-native/compare`, `crates/anon-rpc-tor-sim/arti`, `crates/anon-rpc-tor-wasm/roots/oracle`, `libs/platform-dirs/compare`, `libs/tls-stream/interop` and `libs/zstd-decoder/bench`. The `side` job of `.github/workflows/ci.yml` runs clippy and tests in each.
- `impl/` has three npm install roots, each with its own `bun.lock`. The workspaces in `impl/package.json` are what the release's harness builds and the Tor worker's `build.sh` use. `impl/site` holds the site, and the tests' KPS peers import `impl/third_party/kpstreams-server` by path. Keep a package out of the workspaces unless a release build or a workspace's check uses it. The release installs `impl/` with `--production`, so a package that the harness builds need goes in the `dependencies` of `impl/package.json`, and a test-only package goes in `devDependencies`.
- `cargo xtask generate` rewrites the generated files, and `--check` reports each one that differs. It needs `bun install` in `impl/` and the cargo-about version that `CARGO_ABOUT` in `xtask/src/notices.rs` names.
- `libs/rsa/lean/vectors/tor.py` rewrites `tor-unprefixed.txt` from a saved consensus and authority certificates; its docstring names the inputs.
- `lean/lakefile.lean` is the Lean workspace, one package per library or crate that has Lean. Add a package with one `require` line.

## Gotchas

- Lake runs git in its package directories, so an inherited `GIT_DIR` points it at this repository's config. `lean/harness/check.sh` unsets git's repository variables before Lake runs; a script that runs Lake outside the harness must unset them too.
- The side workspaces build into their own `target/`, so build them from inside their directory or with `--manifest-path`.
- The Lean extractions of the SIMD kernels (sha2-hmac, keccak-kmac, aes-gcm, chacha20-poly1305) match the committed files only on an aarch64 host.

## Testing

Don't write unit tests. Behavior is tested by simulation seeds through the public API. The only other tests are known-answer vectors, fuzz targets, Lean and Kani proofs, C ABI and N-API marshalling tests, and the live bootstrap gates. Every bug fix adds a check that failed before the fix: the minimized seed that found it, a vector, or a fuzz input.

A seed checks whole operations under every interleaving and fault the simulator can produce, which a test of one function can't.

## Decisions the code doesn't show

- Every crate in the release dependency trees of `anon-rpc`, `anon-rpc-c-abi`, `anon-rpc-wire`, `anon-rpc-catalog` and `anon-rpc-specifier` is first-party, and so is every crate in the release tree of `anon-rpc-node`. `anon-rpc-tower` and `anon-rpc-alloy` are adapters for third-party APIs and sit outside that rule. The packages split the same way. The Kotlin library `anon-rpc` depends on kotlinx-coroutines only, and the Flutter package `anon_rpc_rs` on `ffi`, `hooks`, `code_assets` and `path_provider` only. Their OkHttp and `package:http` adapters are the `anon-rpc-okhttp` module and the `anon_rpc_rs_http` package. Tests, benches and fuzz targets use third-party crates only as oracles (Arti, rustls, hyper, serde_json, syn) and as tooling. xtask depends on no third-party crate.
- The Tor client in `crates/anon-rpc-tor` is sans-I/O and `no_std`: the driver in `crates/anon-rpc-tor-native` gives it the time, randomness, socket events and storage results, and carries out what it asks. The `clippy.toml` of the client, the driver and `anon-rpc` refuses clocks, OS entropy, thread-locals, locks, atomics, `OnceLock`, `LazyLock` and hash-map iteration, and the driver's also refuses thread spawns. Each keeps its state in one owner behind a bounded mailbox.
- Arti is the oracle for the Tor client. Where this client refuses an input that Arti accepts, the reason is recorded in `plans/active/first-party-floor.progress.md`, and the fuzz target says so in its assertion.
- `assert!` stays on in release for invariants. Bad input from a relay, a gateway, a host or the user is an operating error with a typed error, so don't assert on it. An expensive check goes behind the `sim` and `fuzz` features.
- Give every loop, queue, retry and poll a named constant bound and a typed error at the bound. A `while` or `loop` that ends for another reason carries a `// Bound:` marker that says why it ends.
- Rust carries no comments except `// SAFETY:` comments, the `# Safety` section of an unsafe item's documentation, `// Bound:` loop markers and markers a tool reads. A fact goes in a name, a type, a named constant or an assertion; a spec reference or a rationale goes on the docs page for that code.
- Suppress a lint only where the code can't change, with `#[expect(<lint>, reason = "...")]` on the narrowest item.
- Keep functions at 70 lines or fewer, and write loops instead of recursion.
- Give state in a release crate one owner instead of a `Mutex`, `RwLock` or `Condvar`: an actor behind a bounded mailbox, a oneshot, std atomics, or thread park and unpark for a blocked C caller. A lock that an OS or FFI boundary forces takes an allowlist row that states the boundary.
- Never allocate from a length a peer sent; read it against the bytes in hand first.
- Change a docs page in the commit that changes the code it describes.
- The root `Cargo.toml` sets the release `opt-level` per crate. `docs/release-profile.md` gives the measurement behind each row; change a row with its measurement on that page.

## Commits

- Sign every commit; the repository's git config signs with SSH.
- Never run `git stash`. Never export `GIT_*`, `CARGO_TARGET_DIR` or `CARGO_PROFILE_DEV_DEBUG`.
- Pushing, pull requests, publishing, the onchain specifier deploy and releases wait for the owner.
