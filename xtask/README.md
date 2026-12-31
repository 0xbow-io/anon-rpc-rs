# xtask

`xtask` runs the repository's maintenance commands through `cargo xtask`, the alias in `.cargo/config.toml`. It is a member of the root workspace and depends on no crate from outside the repository. It reads Rust with its own reader in `src/rust/`, for the hygiene checks and the C header. The commands are:

- `cargo xtask generate [--check]` writes every generated file, copied file, licence copy, synced version and lockfile, or reports each one that differs.
- `cargo xtask audit [--report <path> --state <path> [--pinned-actions]]` checks the lockfiles against the advisory databases, and `cargo xtask audit message <event> <issue-url> <state>` prints the Slack message for a change to the tracking issue.
- `cargo xtask hygiene` runs the static checks on the repository's Rust code.
- `cargo xtask package [--allow-dirty]` packages and verifies `anon-rpc` with every local crate it builds on, without uploading anything.

## Generated files

`cargo xtask generate` renders each file from one source, and `--check` fails on any file that differs from its rendering:

- The C header `crates/anon-rpc-c-abi/include/anon_rpc.h`, from the C ABI crate's Rust declarations. The Rust signatures are the source: each export's signature must match its shape in `anon_rpc_catalog::c_abi::c_abi_exports`, and every row of that table must name an export. The Dart FFI bindings come from a copy of the rendered header, so they never bind a stale header on disk.
- The Kotlin JNI layer, the C adapter `anon_rpc_jni.c` and the `Native` object, rendered from the C ABI's export table. Each shape of export has one rendering, so the adapter only converts arrays and handles.
- Each lane's `ErrorCode`, in the order of the C ABI's statuses: the status of `ERROR_CODES[i]` is `i + 1`.
- Each lane's wire types and codecs, rendered from `anon_rpc_catalog::wire`. In Dart and TypeScript, a union with bare alternatives is the matching native value, and a union of tag objects is a sealed class or its JSON form. The Kotlin and Swift codecs are opt-in API for the React Native module, so applications see only the public types. A TypeScript encoder checks a number as its decoder does, because `JSON.stringify` writes `NaN` and `Infinity` as `null`, which a decoder reads as absent.
- Each lane's set of Tor exit failure kinds and its check of a failure's `torKind`, from `anon_rpc_catalog::TOR_EXIT_FAILURE_KINDS`.
- The C ABI's function table, `crates/anon-rpc-c-abi/src/abi/functions.rs`, and its Dart binding `packages/flutter/lib/src/functions.g.dart`, from `anon_rpc_catalog::c_abi::c_abi_exports`.
- The prepared root tables of `tls-stream` and the browser worker, each `prepared.rs`, from the certificates in `libs/tls-stream/crates/tls-stream/src/roots.der`.
- The source files a package carries as a copy of another package's, so that it builds on its own. Each copy starts with a notice naming its source, and the React Native copies import a sibling module by its name, as a bundler resolves it. The same pass checks that the worker types' `KpsErrorCode` lists exactly `ERROR_CODES`, that every harness models the same fetch-init members (SPEC §9.1), and that every harness reserves the same failure detail keys (SPEC §8).
- The worker fixtures of the `anon-rpc` tests, built from the workers in `impl/` by their `build.mjs`, and a manifest of every fixture's keccak256 that each lane's tests read.
- The `WorkerSpecifier` artifact that `anon-rpc-specifier` deploys and verifies, from a clean `forge build`: the solc version, the ABI, the creation bytecode and the standard-JSON input with only the keys solc reads, because forge's own keys carry absolute paths.
- `THIRD-PARTY-LICENSES.md`, the crates that the released packages compile in, from `cargo metadata`, with each crate's MIT licence file and a `LICENSE-MIT-PROJECT` file for each project whose code a crate contains. A crate that isn't offered under MIT is an error.
- The workspace version in each package manifest, lockfile entry and install guide that names the release. That covers the adapters, which set their own version as workspaces of their own, and the release crates' entries in each side workspace's `Cargo.lock`.
- Each package's copy of the licence, and the `linguist-generated` lines of `.gitattributes`.
- Every tracked `Cargo.lock`, which `cargo update --workspace` brings in line with its manifests. It keeps each third-party version that the lockfile has, and `--check` runs it with `--locked`. It reads the registry's index and downloads no crate.

A copy can be the source of a bundle built in the same pass, so a pass that writes anything is followed by another, up to `GENERATE_PASSES_MAX` passes.

## Packaging

The crates under `anon-rpc` are unpublished and mostly `publish = false`, so `cargo package -p anon-rpc` alone can't resolve them, and cargo packages several crates against each other only when they may go to the same registry. `cargo xtask package` reads `cargo metadata`, takes the crates that `anon-rpc` builds on through normal and build dependencies, and packages each with `cargo package --locked` in dependency order. Each `.crate` is unpacked into `target/package-set`, a directory source that replaces crates.io for the next crate's `cargo package`, so each crate verifies against the packaged form of the ones before it. The packages build in `target/package-set-build`, which each run starts empty: cargo never rebuilds a registry crate it has built once, so a shared target directory would verify against a stale build of an earlier run's package. A dev-dependency that carries a version orders the crates too, so a dev-dependency that would close a cycle carries none and cargo leaves it out of the package. Every path dependency of these crates carries the version of the crate it names; `cargo xtask generate` keeps the versions of the release crates' dependencies in `crates/anon-rpc` and `crates/anon-rpc-tor-native` at the workspace version.

## Dependency audit

`cargo xtask audit` checks every lockfile against the OSV database, each tracked `Cargo.lock` included, with osv-scanner, with an empty configuration so that no `osv-scanner.toml` in the tree hides an advisory. It reports each advisory with its fix: whether `cargo update -p` or `bun audit fix` reaches a fixed release. `cargo update -p` moves only the one crate, so the rest of the lockfile stays, such as the libc that the iOS build pins. RustSec advisories carry only a CVSS score, which the report maps to GitHub's severity levels so that both rank together.

An advisory needs action unless `dependency-audit.toml` accepts it. An acceptance records the facts it was made on (the locked versions, the lockfiles, what pulls the package in, and the requirements that hold the fix back) and a review date, and it lapses when any of them changes. A Cargo or Bun acceptance of a fixed advisory names the requirement that holds the fix back, because the audit reads requirements from crates.io and npm. An acceptance that matches no advisory needs removing.

The tracking issue's title and the Slack message say "dev/test only" when no finding is in a lockfile that `RELEASED_LOCKFILES` in `src/audit/osv.rs` lists. Those are the root lock and the locks of the Kotlin, Flutter, Alloy and Tower packages, which have third-party dependencies of their own.

The command exits with 0 when no advisory needs action, 1 when one does, and 2 when the audit can't run. osv-scanner exits with 0 for no advisories and 1 for some; any other status fails the scan. A package whose advisories no group accounts for also fails the scan.

The report escapes every ASCII punctuation character of advisory-database text and folds its line breaks, so that text can't add links, images, HTML or table cells. The prompt that the tracking issue offers to a coding agent holds only what the audit establishes: advisory IDs, severities, packages, versions, lockfiles and fixes. An ID or a version enters the prompt only when it reads as letters, digits and `.+_:~-`, because anything else could carry instructions. `cargo xtask audit message` renders the Slack message for a change to the tracking issue, with Slack's reserved characters escaped.

## Static checks

`cargo xtask hygiene` reads every tracked `.rs` file outside `third_party/` and runs the checks in the following table. It exits with 0 when every finding is on the allowlist and every allowlist row matches a finding. It exits with 1 on a finding missing from the allowlist or on a stale row, and with 2 when it can't run, for example on a file that doesn't parse.

Each check finds the code that breaks one rule:

| Check | Refuses | Scope |
| --- | --- | --- |
| `comment` | Any comment except a `// SAFETY:` group, the `# Safety` section of an item's documentation, a `// Bound:` group, and the markers a tool reads (`@generated`, a generated file's notice, and the docs-site `[!region`, `[!include` and `[!code` markers) | Every tracked Rust file except the Arti code in `crates/anon-rpc-tor/fuzz/oracle/` |
| `loop-bound` | A `while` or `loop` unless its condition or body names an upper-case constant with a `MAX` segment, such as `RETRIES_MAX`, or a `// Bound:` comment sits right before it | Release and tool crate sources |
| `fn-length` | A function, method or default trait method that spans more than `FN_LINES_MAX` lines, 70, from `fn` to its closing brace | Release and tool crate sources |
| `recursion` | A cycle in a crate's call graph: a function that calls itself directly, through other functions of the crate, or through a re-export | Release and tool crate sources |
| `debug-assertion` | `debug_assert!`, `debug_assert_eq!` and `debug_assert_ne!`, because an invariant check stays on in release | Release and tool crate sources |
| `banned-text` | `#[allow(` and `#![allow(`, because a lint is suppressed only with `#[expect(lint, reason = "...")]` on the narrowest item | Release files |
| `owned-code` | A copy of code that has one home: the secp256k1, P-256 and P-384 constants of `libs/ecc`, the base64 alphabet of `ct-base64`, the `Choice` type of `ct-choice`, assembly barriers and volatile writes | Release files |
| `lock` | `Mutex`, `RwLock`, `Condvar` and the parking_lot and spin lock types, by name or through a `use` rename anywhere in the crate, because state has one owner | Release files |
| `lint-table` | A crate manifest whose `[lints]` table doesn't set clippy's `all`, `pedantic`, `allow_attributes` and `allow_attributes_without_reason` to `warn` or `deny`, and `unsafe_code` to `deny` or `forbid`, either itself or through `[workspace.lints]` | Release and tool crates |
| `lint-root` | A crate root, `src/lib.rs` or `src/main.rs`, that doesn't deny `clippy::expect_used`, `clippy::indexing_slicing`, `clippy::panic`, `clippy::unreachable` and `clippy::unwrap_used` outside tests | Release and tool crates |
| `lint-config` | A `rustflags`, `rustdocflags`, `linker`, `runner`, `rustc`, `rustdoc` or wrapper key, or `build.target`, in `.cargo/config.toml`, which changes how every crate compiles or lints | `.cargo/config.toml` |
| `lint-broad` | An `allow` of `warnings`, `clippy::all`, `clippy::pedantic` or `unsafe_code`, and a `deny(warnings)`, which breaks the build on a new toolchain's lint instead of in CI | Every tracked Rust file |

The release crates are the crates in the release dependency trees, listed in `SHIPPED_CRATES` in `xtask/src/hygiene/scope.rs`. The tool crates are `bench`, `x509-verify-rustls` and `xtask`, listed in `TOOL_CRATES` in the same file. A `lint-table` or `lint-root` finding is on the manifest's `[package]` line or the root's first line. CI runs clippy with `-D warnings`, so a group at `warn` fails CI like one at `deny`. Their sources are the files under each crate's `src/`, except test modules: files under a `tests/` directory, `src/**/tests.rs`, and every module declared under `#[cfg(test)]`. The release files are the release crates' sources outside directories named `bench`, `benches`, `compare`, `examples`, `extensions`, `fuzz`, `tests` or `vectors`, or ending in `-bench` or `-fuzz`. Within a file, every check skips four kinds of item:

- An item under `#[test]`.
- An item under a `cfg` that only tests, Kani, Miri or fuzzing set.
- An item under the `fuzz`, `sim` or `test-route` feature.
- An item under a `cfg` that is always false, such as `cfg(any())`.

A `scan-coverage` step fails when a crate's `Cargo.toml` sits in a directory that is in neither `SHIPPED_CRATES` nor `TOOL_CRATES` and isn't exempt. A crate in a directory named `bench`, `compare` or `fuzz` is exempt. So are the other benchmarks, vector generators, the simulator, test support and the oracles the fuzz targets compare against, which `TOOLING` in `xtask/src/hygiene/coverage.rs` lists with their reasons. The step also fails on an entry of either list that holds no crate, on a directory that is in both, and on a crate in a library's `crates/` directory that isn't in `SHIPPED_CRATES`, because benchmarks go in the library's `bench/` and oracles in its `oracles/`. A `scan-coverage` failure exits with 2.

A `published-dependencies` step reads the manifests of the npm, Kotlin, React Native and Flutter packages and fails when one depends on anything but the first-party packages, its platform and the few exceptions that `PUBLISHED` in `xtask/src/hygiene/published.rs` lists. The adapters `anon-rpc-okhttp` and `anon_rpc_rs_http` aren't in the list, because a third-party API is what they adapt.

Before it reads the tree, every check runs on a fixed negative case and compares what it finds with the expected lines. A check that misses a case it must catch, or flags one it must pass, stops the command with an error, so a broken scan can't report a clean tree.

### The allowlist

`xtask/hygiene-allowlist.tsv` holds the findings that the command accepts: code that other branches still change, which follows the rules when those branches land. Each row has three tab-separated fields:

1. The check, such as `comment`.
2. The file's path from the repository root.
3. The 64-bit FNV-1a hash of the finding's line with its leading and trailing whitespace removed, as 16 lowercase hex digits.

A `lock` row adds a fourth field, `os: <boundary>` or `ffi: <boundary>`, with the OS or FFI boundary that forces the lock. The boundary's description has at least 16 characters. The command refuses a `lock` row without one, and a row of any other check with one.

A row matches one finding, so a file with the same line twice needs two rows. The hash keys a row to the line's text and not its number, so code that moves keeps its rows, and a changed line is a new finding.

The allowlist only shrinks. When you fix a finding, remove its row: the command fails on a row with no finding, and prints the row to remove. For a new finding, the command prints the row that matches it, but fix the code instead of adding the row.

## Checks

`cargo test -p xtask --locked` runs the known-answer vectors in `xtask/vectors/`:

- `version.json`: the version rewrites of each manifest and lockfile kind, and of the release references in documents.
- `ffi.json`: headers rendered from small C ABI crates, and the declarations the header generator refuses. It refuses a `cfg`, a type without a C name, a renamed or generic export, and an export table that doesn't match the signatures.
- `jni.json`: the Kotlin constants generated from the C header.
- `notices.json`: the crates reached from `cargo metadata`, which follow normal dependencies only, and refuse a missing crate and one not offered under MIT.
- `toml.json`: the TOML documents that the manifest reader in `src/toml.rs` reads, and the documents it refuses. It reads the TOML that the manifests, `.cargo/config.toml` and `dependency-audit.toml` use: strings, decimal integers, booleans, local dates, arrays, inline tables, tables and arrays of tables. It refuses floats, times, other integer bases, TOML 1.1's additions, and a key or a table defined twice.
- `semver.json`: the versions that the audit's version reader accepts and refuses, and their precedence, from the Semantic Versioning 2.0.0 specification and its regular-expression test strings. A version's build metadata breaks a tie in precedence, as the `semver` crate's ordering does.
- `audit.json`: CVSS levels, OSV ranges and groups, Bun lockfile keys, advisory rendering, the report fingerprint, the agent prompt and the Slack message.

The side workspace `xtask/fuzz` compares the Rust reader with syn and proc-macro2, the TOML reader with the `toml` crate, and the version reader with the `semver` crate:

- `cargo run --release --manifest-path xtask/fuzz/Cargo.toml --example oracle -- rust [--mutations N]` compares each tracked `.rs` file's tokens, items, attributes, paths, method calls, macros, loops and patterns, with their lines and columns. It then compares N mutations of each file. `toml [--mutations N]` does the same for the TOML reader, `semver [--inputs N]` compares N generated versions, 1,000,000 by default, and `replay` runs the inputs in `xtask/fuzz/corpus/`.
- `cargo +nightly fuzz run rust`, `toml` and `semver` from `xtask` run the same comparisons under libFuzzer. proc-macro2 keeps no span locations in a fuzzing build, so the `rust` target compares items, attributes and nodes without lines, columns or tokens.

Where syn refuses an input, the Rust reader refuses it too. The reader also refuses identifiers outside ASCII and syntax that the repository doesn't use, such as `become`, `box` patterns, trait aliases and `default` impls. Each refusal is an error that gives the file and line.
