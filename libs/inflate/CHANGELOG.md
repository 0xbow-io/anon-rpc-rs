# Changelog

## [Unreleased]

### Added

- `decompress`, which decodes one zlib or gzip member of a whole input under an output cap, and returns the output and the bytes after the member. A stream past the cap is `Error::OutputCap` and a cut one `Error::Truncated`; the output grows by doubling, never past one byte more than the cap.
- `Inflate`, which decodes a member as it arrives: each call takes input, writes at most the room the caller grants into the caller's vector, and returns `Status::StreamEnd` or `Status::Pending`. `produced_bytes` counts its output.
- `Error`, with a variant for each fault zlib reports, raised where zlib raises it, and `Error::message`, zlib's message for it. `Error::ALL` lists the variants.
- The decoder comes from the privacy-pools relayer's `http/inflate.rs`, with the portable Adler-32 and CRC-32 of its `crypto` crate and without their instruction paths, so the crate forbids `unsafe`.
- Known-answer vectors answered by zlib-rs, a Lean specification that gives every answer, a differential against zlib-rs as a libFuzzer target and a seeded replay, and a benchmark on a Tor consensus.
