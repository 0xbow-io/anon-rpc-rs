# Repository agent guide

## Commands

- `cargo clippy -p <crate> --all-targets` and `cargo test -p <crate> --locked` check one crate. Run only the checks for the crate you change while planned work remains, and the full validation once, on the final commit.
- `cargo xtask hygiene` runs the static checks on the Rust code: comments, loop bounds, recursion, debug assertions, lint suppressions, copies of code with one home, and locks. `xtask/README.md` describes each check and the allowlist, which only shrinks.
- Each library under `libs/` keeps its own checks: `libs/<lib>/lean/check.sh` and `libs/<lib>/crates/<crate>/lean/check.sh` run its Lean specification and proofs through `lean/harness/check.sh`, and `libs/<lib>/fuzz` is a separate cargo workspace for `cargo +nightly fuzz run <target>`.
- `crates/anon-rpc-tor/fuzz` runs the Tor client's parsers beside Arti 0.49's: `cargo +nightly fuzz run link`.
- `libs/rsa/lean/vectors/tor.py` rewrites `tor-unprefixed.txt` from a saved consensus and authority certificates; its docstring names the inputs.
- `lean/lakefile.lean` is the Lean workspace, one package per library or crate that has Lean. Add a package with one `require` line.

## Gotchas

- Lake runs git in its package directories, so an inherited `GIT_DIR` points it at this repository's config. `lean/harness/check.sh` unsets git's repository variables before Lake runs; a script that runs Lake outside the harness must unset them too.
- The library fuzz and bench directories are their own cargo workspaces, so build them from inside their directory.
- The Lean extractions of the SIMD kernels (sha2-hmac, keccak-kmac, aes-gcm, chacha20-poly1305) match the committed files only on an aarch64 host.

## Testing

Don't write unit tests. Behavior is tested by simulation seeds through the public API. The only other tests are known-answer vectors, fuzz targets, Lean and Kani proofs, C ABI and N-API marshalling tests, and the live bootstrap gates. Every bug fix adds a check that failed before the fix: the minimized seed that found it, a vector, or a fuzz input.

A seed checks whole operations under every interleaving and fault the simulator can produce, which a test of one function can't.

## Decisions the code doesn't show

- Every crate in the release dependency trees of `anon-rpc`, `anon-rpc-c-abi`, `anon-rpc-node`, `anon-rpc-wire`, `anon-rpc-catalog` and `anon-rpc-specifier` is first-party. Tests, benches, fuzz targets and xtask use third-party crates only as oracles (Arti, rustls, hyper, serde_json).
- The Tor client in `crates/anon-rpc-tor` is sans-I/O: the driver gives it the time, randomness, socket events and storage results, and carries out what it asks. Its `clippy.toml` refuses clocks, OS entropy, thread spawns and hash-map iteration.
- Arti is the oracle for the Tor client. Where this client refuses an input that Arti accepts, the reason is recorded in `plans/active/first-party-floor.progress.md`, and the fuzz target says so in its assertion.
- `assert!` stays on in release for invariants. Bad input from a relay, a gateway, a host or the user is an operating error with a typed error, so don't assert on it. An expensive check goes behind the `sim` and `fuzz` features.
- Give every loop, queue, retry and poll a named constant bound and a typed error at the bound. A `while` or `loop` that ends for another reason carries a `// Bound:` marker that says why it ends.
- Rust carries no comments except `// SAFETY:` comments, the `# Safety` section of an unsafe item's documentation, `// Bound:` loop markers and markers a tool reads. A fact goes in a name, a type, a named constant or an assertion; a spec reference or a rationale goes on the docs page for that code.
- Suppress a lint only where the code can't change, with `#[expect(<lint>, reason = "...")]` on the narrowest item.
- Keep functions at 70 lines or fewer, and write loops instead of recursion.
- Give state in a release crate one owner instead of a `Mutex`, `RwLock` or `Condvar`: an actor behind a bounded mailbox, a oneshot, std atomics, or thread park and unpark for a blocked C caller. A lock that an OS or FFI boundary forces takes an allowlist row that states the boundary.
- Never allocate from a length a peer sent; read it against the bytes in hand first.
- Change a docs page in the commit that changes the code it describes.

## Commits

- Sign every commit; the repository's git config signs with SSH.
- Never run `git stash`. Never export `GIT_*`, `CARGO_TARGET_DIR` or `CARGO_PROFILE_DEV_DEBUG`.
- Pushing, pull requests, publishing, the onchain specifier deploy and releases wait for the owner.
