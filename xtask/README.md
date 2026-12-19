# xtask

`xtask` runs the repository's maintenance commands through `cargo xtask`:

- `cargo xtask generate [--check]` writes every generated file, copied file, licence copy and synced version, or reports each one that differs.
- `cargo xtask audit` checks the lockfiles against the advisory databases. The `audit` module's documentation covers its report, state and Slack message forms.
- `cargo xtask hygiene` runs the static checks on the repository's Rust code.

## Static checks

`cargo xtask hygiene` reads every tracked `.rs` file outside `third_party/` and runs the checks in the following table. It exits with 0 when every finding is on the allowlist and every allowlist row matches a finding. It exits with 1 on a finding missing from the allowlist or on a stale row, and with 2 when it can't run, for example on a file that doesn't parse. CI runs it in the `rust` job of `.github/workflows/ci.yml`.

Each check finds the code that breaks one rule in `AGENTS.md`:

| Check | Refuses | Scope |
| --- | --- | --- |
| `comment` | Any comment except a `// SAFETY:` group, the `# Safety` section of an item's documentation, a `// Bound:` group, and the markers a tool reads (`cbindgen:`, `@generated`, the docs-site region markers) | Every tracked Rust file except the Arti code in `crates/anon-rpc-tor/fuzz/oracle/` |
| `loop-bound` | A `while` or `loop` unless its condition or body names a `*_MAX` constant or a `// Bound:` comment sits right before it | Release crate sources and `xtask` |
| `recursion` | A cycle in a crate's call graph: a function that calls itself directly, through other functions of the crate, or through a re-export | Release crate sources and `xtask` |
| `debug-assertion` | `debug_assert!`, `debug_assert_eq!` and `debug_assert_ne!`, because an invariant check stays on in release | Release crate sources and `xtask` |
| `banned-text` | `#[allow(` and `#![allow(`, because a lint is suppressed only with `#[expect(lint, reason = "...")]` on the narrowest item | Release files |
| `owned-code` | A copy of code that has one home: the secp256k1, P-256 and P-384 constants of `libs/ecc`, the base64 alphabet of `ct-base64`, the `Choice` type of `ct-choice`, assembly barriers and volatile writes | Release files |

The release crates are the crates in the release dependency trees, listed in `SHIPPED_CRATES` in `xtask/src/hygiene/scope.rs`. Their sources are the files under each crate's `src/`, except test modules: files under a `tests/` directory, `src/**/tests.rs`, and every module declared under `#[cfg(test)]`. The release files are those sources outside `bench`, `examples`, `fuzz`, `tests` and `vectors` directories. Within a file, every check skips three kinds of item:

- An item under `#[test]`.
- An item under a `cfg` that only tests, Kani, Miri or fuzzing set.
- An item under the `arti`, `fuzz`, `serde-reference`, `sim` or `test-route` feature.

A `scan-coverage` step fails when a crate's `Cargo.toml` sits in a directory that is neither in `SHIPPED_CRATES` nor exempt. The exempt crates are benchmarks, fuzz targets, vector generators, the simulator, test support and the oracles the fuzz targets compare against; `TOOLING` in `xtask/src/hygiene/coverage.rs` lists each one with its reason.

Before it reads the tree, every check runs on a fixed negative case and compares what it finds with the expected lines. A check that misses a case it must catch, or flags one it must pass, stops the command with an error, so a broken scan can't report a clean tree.

### The allowlist

`xtask/hygiene-allowlist.tsv` holds the findings that the command accepts: code that other branches still change, which follows the rules when those branches land. Each row has three tab-separated fields:

1. The check, such as `comment`.
2. The file's path from the repository root.
3. The 64-bit FNV-1a hash of the finding's line with its leading and trailing whitespace removed, as 16 lowercase hex digits.

A row matches one finding, so a file with the same line twice needs two rows. The hash keys a row to the line's text and not its number, so code that moves keeps its rows, and a changed line is a new finding.

The allowlist only shrinks. When you fix a finding, remove its row: the command fails on a row with no finding, and prints the row to remove. For a new finding, the command prints the row that matches it, but fix the code instead of adding the row.
