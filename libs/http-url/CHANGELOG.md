# Changelog

## [Unreleased]

The http-url library has no release, and its API might change before 0.1.0.

### Added

- `Url`, which parses absolute `http:` and `https:` URLs as the `url` crate 2.5.9 parses them, with `parse`, `join`, `as_str`, `is_https`, `has_userinfo`, `host`, `host_str`, `port`, `port_or_default`, `authority`, `path_and_query`, `without_fragment`, and `same_origin`.
- `Host`, `ParseError`, and `MAX_INPUT_BYTES`.
- `ParseError::Unsupported` for a host that needs IDNA: a non-ASCII code point or a `%`. An ASCII host with an `xn--` label is lowercased and kept, as the WHATWG standard of 8 December 2026 does.
- `bench/`, which measures `parse`, `join`, and the per-request accessors against `url` 2.5.9.
- `Url::without_fragment_str`, which borrows the text before the fragment, and `Url::into_string_without_fragment`.

### Changed

- `parse` and `join` allocate the serialization once, and `Url` keeps 32-bit offsets. `join` returns `ParseError::TooLong` for a base too long to take another input within them.
