# Changelog

## [Unreleased]

The platform-dirs library has no release, and its API might change before 0.1.0.

### Added

- `data_local_dir` and `cache_dir`, which find the user's local data and cache directories from `HOME`, `XDG_DATA_HOME`, `XDG_CACHE_HOME` and `LOCALAPPDATA` by the rules of `dirs` 7.0.0 on macOS, iOS, Linux, Android, the BSDs, Windows and `wasm32`.
- `Rule`, with `Rule::HOST`, `Rule::data_local_dir` and `Rule::cache_dir`, which apply one target's rule to an environment that the caller passes as a function.
- `bench/`, which times both functions and counts their allocations against `dirs` 7.0.0.
