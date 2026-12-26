# http-url

http-url parses absolute `http:` and `https:` URLs and resolves links and redirect targets against them, with the serialization and components that the WHATWG URL Standard gives. It reads them as the `url` crate 2.5.9 reads them, which `anon-rpc` used for the same job, and has no dependencies.

```rust
let url = http_url::Url::parse("HTTPS://Example.COM:443/a/../b?q#top")?;
assert_eq!(url.as_str(), "https://example.com/b?q#top");
assert_eq!(url.authority(), "example.com");
assert_eq!(url.path_and_query(), "/b?q");
let next = url.join("//cdn.example.com/c")?;
assert!(!next.same_origin(&url));
```

## API

`Url` holds the serialization and the offsets of its components, and its accessors slice it:

| Item | Gives |
| --- | --- |
| `Url::parse` | An absolute URL, or a `ParseError` |
| `Url::join` | The input parsed with the URL as its base, as a browser resolves a link or a `Location` header |
| `as_str` | The serialization (the WHATWG `href`) |
| `is_https`, `has_userinfo` | Whether the scheme is `https`, and whether the URL has a username or a password |
| `host`, `host_str` | The host as a `Host` (a domain, an IPv4 address, or an IPv6 address), and as serialized, with an IPv6 address in brackets |
| `port`, `port_or_default` | The port when it differs from the scheme's default, and the port with 80 or 443 filled in |
| `authority` | `host[:port]`, without the userinfo |
| `path_and_query` | The path and any query, the target of an HTTP request |
| `without_fragment`, `without_fragment_str`, `into_string_without_fragment` | The URL without the fragment, as a copy, as a borrowed `&str`, or as the `String` that holds the serialization |
| `same_origin` | Whether two URLs share scheme, host, and port |

`ParseError` tells the cases apart: `TooLong`, `Relative` (an input without a scheme, parsed without a base), `Scheme` (a scheme other than `http` or `https`), `Host`, `Ipv4`, `Ipv6`, `Port`, and `Unsupported`.

## What it parses

The parser follows the basic URL parser of the WHATWG URL Standard for the two schemes:

- It trims leading and trailing C0 controls and spaces, removes every tab and newline, and lowercases the scheme.
- It reads backslashes as slashes, and takes any number of slashes after the scheme.
- It lowercases the host, and refuses an empty host or a forbidden domain code point: a C0 control, a space, a DEL, or one of `%#/:<>?@[\]^|`.
- A host that ends in a number is an IPv4 address, read in decimal, octal, or hexadecimal parts, with fewer than four parts allowed. A host in brackets is an IPv6 address, written back in its compressed form.
- It drops a port that equals the scheme's default and refuses a port greater than 65535.
- It percent-encodes the userinfo, path, query, and fragment with the standard's encode sets, using the special-query set for the query.
- It removes `.` and `..` path segments, including their `%2e` forms, and gives an empty path as `/`.
- `join` resolves a scheme-relative `//host`, an absolute path, a relative path, a query alone, and a fragment alone. An input with another scheme, such as `ftp:` or `javascript:`, returns `ParseError::Scheme`.

`url` 2.5.9 departs from the standard in two places for these schemes, and http-url keeps both, so it gives what `anon-rpc` got before:

- `join` reads exactly two forward slashes as the start of a host. So `///test` joined to `http://example.org/` fails with an empty host, where the standard gives `http://test/`. The seven such vectors in the WHATWG suite fail in `url` too, and `url` lists them in its `expected_failures.txt`.
- A `..` segment doesn't remove a segment that looks like a Windows drive letter, which the standard does only for `file:` URLs. So `http://h/c:/..` gives `http://h/c:/`, where the standard gives `http://h/`.

## What it refuses

The standard runs a host that isn't ASCII through IDNA: UTS #46 mapping, normalization, and Punycode. http-url leaves IDNA out, because it needs Unicode tables, and returns `ParseError::Unsupported` for each host that needs it:

- A host with a non-ASCII code point, such as `bücher.de` or a full-width `Ｇｏ.com`.
- A host with a `%`, which the standard percent-decodes before IDNA.

An ASCII host is lowercased and kept, as the standard of 8 December 2026 does in section 3.3 when beStrict is false, whatever Unicode ToASCII says of it. So a label that starts with `xn--` is kept as it is written, even when it isn't valid Punycode, as in `a.b.c.xn--pokxncvks`. `url` 2.5.9 decodes such labels and refuses an invalid one. A TLS connection to such a host still needs a certificate for that exact name, because `x509-verify` compares the reference name's bytes with the certificate's, without regard to ASCII case. Hosts with a non-ASCII code point or a `%` are the only inputs that `url` accepts and http-url refuses. A host in brackets goes to the IPv6 parser before these checks, as in the standard.

`Url::parse` and `Url::join` read at most `MAX_INPUT_BYTES` (65,536) bytes and return `ParseError::TooLong` for a longer input. `Url` keeps its offsets in 32 bits, so `join` also returns `TooLong` when the base is too long to take another input within them. Each loop runs over the input a bounded number of times, over at most four IPv4 parts or eight IPv6 pieces, or over the 256 byte values of a table.

## Checks

The crate is safe Rust throughout, so Kani has nothing to check. Clippy runs with the pedantic lints:

```sh
cargo clippy -p http-url --all-targets -- -D warnings
```

`cargo test -p http-url` runs the known-answer vectors:

- `tests/whatwg.rs` reads `tests/urltestdata.json`, the WHATWG URL test suite as `url` 2.5.9 includes it. It runs the 469 cases whose input or base is an `http:` or `https:` URL, and checks the serialization, host, port, authority, request target, userinfo, and origin of each. Of these, 212 are URLs that it reads, and 197 are inputs that it refuses as the suite expects. Another 36 resolve to another scheme and return `Scheme`, 10 hosts are refused for IDNA, and 7 are the `join` departures listed earlier. The last 7 are ASCII hosts with an `xn--` label that the suite, older than the standard of 8 December 2026, expects to fail, and that http-url reads.
- `tests/vectors.rs` checks `join` against the examples of RFC 3986 section 5.4.1 and against redirect targets. It checks `same_origin` on pairs that differ in default port, case, IPv6 form, IPv4 form, and userinfo, and one input for each error.

The workspace in `fuzz/` compares http-url with `url` 2.5.9 on every input. For each input that both accept, it compares the serialization, host, port, port with default, request target, authority, and userinfo. It also compares the URL without its fragment, and origin equality with a set of bases. An input that one accepts and the other refuses fails the run, with two exceptions: a refusal for IDNA of an input that holds a non-ASCII code point or a `%`, and an input whose ASCII host has an `xn--` label that `url` refuses as invalid IDNA and http-url reads. A scheme other than `http` or `https` must give `Scheme` when `url` reads it, and an input with no scheme must give `Relative`. The `parse` target reads the bytes as one URL. The `join` target reads a base and an input separated by a 0xFF byte, or takes the base from a fixed list. `corpus/` holds the WHATWG inputs, which `examples/seed.rs` writes. Run each target from `fuzz/`:

```sh
cargo +nightly fuzz run --fuzz-dir . -O parse -- -dict=url.dict -runs=5000000
cargo +nightly fuzz run --fuzz-dir . -O join -- -dict=url.dict -runs=5000000
```

`cargo run --example replay` in `fuzz/` runs the committed corpus through both checks and prints how many inputs each crate accepted and refused.

## Performance

`bench/` measures `parse`, `join`, and the accessors that `anon-rpc` calls for each request against `url` 2.5.9. It builds with the repository's release settings, `lto` and one codegen unit, at `opt-level = "z"`, the workspace default, and at `opt-level = 3`. It times each call in interleaved rounds and gives the median, reads the instructions that `/usr/bin/time -l` reports, and counts allocations with a counting global allocator. Run it from `bench/`:

```sh
cargo run --release
cargo run --profile release-o3
```

The inputs are RPC endpoints, redirect targets, and the WHATWG corpus:

- RPC endpoints with a domain, an IPv4 or IPv6 address, a query, or percent-escapes.
- Redirect targets joined to an Alchemy endpoint: absolute, path-absolute, relative, and scheme-relative.
- The 849 WHATWG inputs in `fuzz/corpus/parse`, and the 170 of them that both crates read.

The accessors run over the 19 endpoints. Instructions and allocations for one call on an Apple M5 Max:

| Call | http-url at `z` | url at `z` | http-url at 3 | url at 3 | http-url allocations | url allocations |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `parse`, domain endpoints | 4,928 | 7,948 | 2,847 | 4,111 | 1.00 | 1.33 |
| `parse`, address endpoints | 5,517 | 8,158 | 2,598 | 4,543 | 1.00 | 2.00 |
| `parse`, endpoints with a query | 5,069 | 7,397 | 2,914 | 3,736 | 1.00 | 1.00 |
| `parse`, endpoints with escapes | 6,206 | 9,833 | 3,534 | 4,791 | 1.25 | 1.75 |
| `parse`, WHATWG corpus | 1,732 | 4,589 | 1,000 | 2,339 | 0.55 | 1.65 |
| `parse`, WHATWG inputs both read | 4,613 | 6,482 | 2,538 | 3,380 | 1.35 | 1.65 |
| `join`, absolute | 5,146 | 7,832 | 2,896 | 3,968 | 1.00 | 1.00 |
| `join`, path-absolute | 2,667 | 4,971 | 1,619 | 3,084 | 1.00 | 2.67 |
| `join`, relative | 2,498 | 4,315 | 1,474 | 2,577 | 1.00 | 2.25 |
| `join`, scheme-relative | 4,843 | 8,107 | 2,403 | 4,741 | 1.00 | 2.67 |
| `authority` | 52 | 93 | 41 | 46 | 0 | 0 |
| `path_and_query` | 44 | 89 | 41 | 41 | 0 | 0 |
| `same_origin` | 105 | 2,380 | 75 | 1,734 | 0 | 3.47 |
| `without_fragment` | 611 | 632 | 465 | 502 | 1.00 | 1.00 |

For `url`, `authority` and `path_and_query` slice the URL by `Position`, `same_origin` compares two `origin()` values, and `without_fragment` clones the URL and clears its fragment, as `anon-rpc` did. The median times rank the crates the same way. A `Url` takes 72 bytes, and a `url::Url` takes 88. Neither crate does I/O.

The parser gets there in these ways:

- It borrows the trimmed input and copies it only when the input holds a tab or a newline.
- It allocates the serialization once, sized from the input it has already read and checked against `MAX_INPUT_BYTES`, plus the base's prefix for `join`. That size leaves room for the slash that an empty path adds, so only percent-encoding grows it.
- It looks up each byte's encode sets in a table and copies each run of bytes outside the set in one step.
- It checks the host in one pass, copies it into the serialization and lowercases it there, and writes ports and IPv4 addresses without the formatting machinery.
- `same_origin` compares slices of the two serializations, where `url` builds an `Origin` for each URL.

## License

MIT or Apache-2.0, at your option. The parser follows the structure of the `url` crate's parser, by the rust-url developers, under the license in `LICENSE-MIT-url`. `tests/urltestdata.json` comes from the web-platform-tests project and is under its 3-Clause BSD License.
