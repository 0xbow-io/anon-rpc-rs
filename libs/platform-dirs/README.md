# platform-dirs

platform-dirs finds the user's local data directory and cache directory from the environment, by the rules the `dirs` crate 7.0.0 follows on each target. It replaces `dirs` in `anon-rpc`, which calls only these two functions, and it has no dependencies and no `unsafe` code.

```rust
let state = platform_dirs::data_local_dir().map(|root| root.join("anon-rpc"));
let cache = platform_dirs::cache_dir().map(|root| root.join("anon-rpc"));
```

## API

| Item | Gives |
| --- | --- |
| `data_local_dir() -> Option<PathBuf>` | The user's local data directory on this target, or `None` |
| `cache_dir() -> Option<PathBuf>` | The user's cache directory on this target, or `None` |
| `Rule` | The four rules: `Apple`, `Xdg`, `Windows` and `Unsupported` |
| `Rule::HOST` | The rule this target compiles to, chosen by the same `cfg` conditions as `dirs` |
| `Rule::data_local_dir(self, env)` | The local data directory under the rule, with `env: impl Fn(&str) -> Option<OsString>` as the environment |
| `Rule::cache_dir(self, env)` | The cache directory under the rule, with `env` as the environment |

`data_local_dir()` is `Rule::HOST.data_local_dir` with `std::env::var_os` as the environment, and `cache_dir()` likewise. Because a rule takes the environment as a function, the known-answer vectors run every target's rule on any host without changing the process's environment.

## Rules

| Target | Rule | `data_local_dir` | `cache_dir` |
| --- | --- | --- | --- |
| macOS, iOS | `Apple` | `$HOME/Library/Application Support` | `$HOME/Library/Caches` |
| Linux, Android, FreeBSD, OpenBSD, NetBSD, DragonFly BSD, and every other target that isn't Windows, macOS, iOS or `wasm32` | `Xdg` | `$XDG_DATA_HOME` when it's absolute, else `$HOME/.local/share` | `$XDG_CACHE_HOME` when it's absolute, else `$HOME/.cache` |
| Windows | `Windows` | `%LOCALAPPDATA%` when it's absolute | `%LOCALAPPDATA%` when it's absolute |
| every `wasm32` target | `Unsupported` | `None` | `None` |

The details follow `dirs` and `dirs-sys` 0.5.0:

- An empty or unset `HOME` gives no home, so the directories under it are `None`.
- An `XDG_*` value counts only when it's absolute, which on Unix means that its first byte is `/`. An empty value, a relative value such as `xdg/cache`, or a value such as `~/cache` falls back to the directory under `HOME`. An absolute value comes back byte for byte, with any trailing `/`, `//` or `..` that it holds.
- The directory under `HOME` joins the two with `/`, and adds no `/` after a home that ends with one, as `PathBuf::push` does on Unix. A relative `HOME` gives a relative directory, as in `dirs`.
- Values that aren't UTF-8 pass through unchanged.
- tvOS, watchOS and visionOS follow the `Xdg` rule, because `dirs` 7.0.0 selects the Apple rule only for `target_os = "macos"` and `"ios"`.

The rules read only `HOME`, `XDG_DATA_HOME`, `XDG_CACHE_HOME` and `LOCALAPPDATA`, and each rule reads only its own variables. The `Unsupported` rule reads none.

### Absolute paths on Windows

The `Windows` rule takes `LOCALAPPDATA` only when `Path::is_absolute` on Windows accepts it, and it decides that from the bytes so that the rule gives one answer on every host:

- A drive letter, a colon and a separator, such as `C:\` or `c:/`. A bare `C:` and the drive-relative `C:x` aren't absolute.
- A verbatim prefix, `\\?\`, written with backslashes.
- A device prefix, `\\.\` or `//./`.
- A UNC prefix, two separators followed by a non-empty server and a non-empty share, such as `\\server\share`.

`SHGetKnownFolderPath`, which `dirs` calls, always returns an absolute path, so the check keeps the `Windows` rule from returning a directory relative to the working directory.

## Differences from `dirs`

`dirs` falls back to an operating system call in two places, and platform-dirs reads the environment instead, because each call needs `unsafe` code. These are the inputs on which the two give different answers:

- **No `HOME` on macOS, Linux, the BSDs and the other `Xdg` targets except Android.** When `HOME` is unset or empty, `dirs` reads the home directory from the user's password database entry with `getpwuid_r`, and platform-dirs returns `None`. Under the `Xdg` rule this matters only when the `XDG_*` variable isn't absolute, because an absolute one never reads `HOME`. On iOS and Android `dirs` has no fallback either, so the two agree there. `anon-rpc` turns `None` into its `Unsupported` error, which asks the caller to pass the directories.
- **Windows reads `LOCALAPPDATA`, not the known folder.** `dirs` calls `SHGetKnownFolderPath` for `FOLDERID_LocalAppData`, and platform-dirs reads the `LOCALAPPDATA` variable that Windows sets from the same folder when the user signs in. The two differ when `LOCALAPPDATA` is unset, empty or relative, where platform-dirs returns `None`, and when a parent process changed it, where platform-dirs returns the changed value. They also differ after the folder moves in the registry until the next sign-in.
- **Redox reads `HOME`.** `dirs` reads the home directory from the Redox user database and ignores `HOME`, and platform-dirs applies the `Xdg` rule with `HOME`. `anon-rpc` doesn't build for Redox.

On every other input the two return the same path, byte for byte.

## Errors and bounds

Each function returns `Option<PathBuf>` and has no other failure. The code has no loop of its own: the `Windows` rule scans `LOCALAPPDATA` once with `split`. The only heap allocation is the `OsString` that `std::env::var_os` returns, which the `Apple` and `Xdg` rules grow once, by exactly the separator and the subdirectory, into the result. An assertion checks the result's length against that sum.

## Checks

- **Known-answer vectors.** `crates/platform-dirs/tests/vectors.rs` runs 28 vectors through every rule, covering a set home, a home with a trailing separator, the root home, a relative home, an empty or unset home, absolute, relative, tilde and empty `XDG_*` values with and without a home, each `XDG_*` variable on its own, and each rule ignoring the other rules' variables. Each vector checks the result byte for byte and that the rule read only its own variables. Two more tables check the absolute-path decisions: 11 `XDG_*` values against `Path::is_absolute` on a Unix host, and 30 `LOCALAPPDATA` values covering drives, UNC, verbatim and device prefixes, which a Windows host also checks against `Path::is_absolute`. A Unix-only vector passes bytes that aren't UTF-8.
- **Differential against `dirs` 7.0.0.** `compare/tests/differential.rs`, in a workspace of its own that holds `dirs`, runs the host's `data_local_dir` and `cache_dir` beside `dirs` in 33 child processes, so changing the environment can't race other tests: the inherited environment, each of 6 `HOME` values (unset, empty, absolute, absolute with a trailing separator, `/`, relative) with each of 5 `XDG_*` settings (unset, empty, absolute, relative, tilde), and an unset and a relative `LOCALAPPDATA`. Each result must match `dirs` byte for byte, or be one of the differences in the preceding section: platform-dirs returns `None` and `dirs` returns a path. On macOS, 46 calls match and 20 are the `HOME` difference.
- **Lints on every target.** Clippy with `-D warnings` passes on the host and on `x86_64-pc-windows-msvc`, `aarch64-unknown-linux-gnu`, `aarch64-linux-android`, `aarch64-apple-ios` and `wasm32-unknown-unknown`.

Run the vectors with `cargo test -p platform-dirs` and the differential with `cargo test --manifest-path libs/platform-dirs/compare/Cargo.toml --locked`.

## Performance

`bench/` compares both functions with `dirs` 7.0.0. It calls each function 200,000 times per sample, over 31 rounds that rotate the order of the four cases, and reports the median and the minimum sample. It counts allocations, reallocations included, with a counting global allocator over 100,000 calls. These numbers come from an Apple M5 Max on 2026-12-19, with load averages of 2.06, 5.86 and 9.63 before the run, in the workspace's release profile (`opt-level = "z"`, LTO, one codegen unit):

| Function | Library | ns/call, median | ns/call, minimum | Allocations/call | Bytes/call |
| --- | --- | ---: | ---: | ---: | ---: |
| `data_local_dir` | platform-dirs | 55.8 | 51.0 | 2 | 58 |
| `data_local_dir` | `dirs` 7.0.0 | 94.0 | 89.9 | 4 | 120 |
| `cache_dir` | platform-dirs | 54.9 | 51.7 | 2 | 45 |
| `cache_dir` | `dirs` 7.0.0 | 70.5 | 67.1 | 3 | 60 |

At `opt-level = 3` the medians are 52.4 and 92.3 for `data_local_dir`, and 51.8 and 67.9 for `cache_dir`, with the same allocations.

`dirs` reads the home into one buffer, then `join` copies it into a second buffer and grows that buffer once or twice as it appends, so a call makes three or four allocations, depending on the lengths. platform-dirs grows the buffer that `var_os` returns, once, to its final length, and returns it as the `PathBuf`. On Windows, platform-dirs reads one variable where `dirs` calls into the shell, and this bench doesn't measure that.

To run it, run `cargo run --release` from `bench/`, or `cargo run --profile release-o3` for the `opt-level = 3` figures.

## License

MIT OR Apache-2.0.
