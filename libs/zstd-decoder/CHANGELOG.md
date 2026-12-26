# Changelog

## [Unreleased]

### Fixed

- On a target with 32-bit pointers, a frame of 512 MiB or more is `Error::Invalid`. Its bit positions wrapped, so the decoder could read the wrong bytes.
- On a target with 32-bit pointers, `decode` no longer panics when the output is within 128 KiB of `isize::MAX` and a block holds more literals than there is room for. It returns `Error::Longer`. An output of exactly `isize::MAX - 128` bytes is `Error::NoMemory` in place of a panic.
- `decode` no longer panics on an FSE table whose states all hold symbols of less than one state. It builds the table as libzstd does, and refuses such a frame only where libzstd does.

### Changed

- `decode` refuses a frame that declares a content size of 2^64-2 or 2^64-1 as `Error::Invalid`, not `Error::Longer`, because the zstd format 0.4.8 reserves both sizes.

### Added

- `decode`, a decoder of one zstd frame (RFC 8878) into memory, from circom-witgen's `circom-witgen-zstd` crate, with its history. It takes the frame, the number of bytes it must hold, and the largest window it may declare, and returns the bytes and whatever follows the frame. It reserves the frame's length and 128 bytes more, holds no byte past that length, and writes the output without zeroing it first. It refuses a frame that needs a dictionary or declares a window past the bound. It also refuses every frame libzstd 1.6.0 refuses, including a block larger than the frame's window, four Huffman streams of fewer than six literals, a Huffman table with no code of its longest length, and FSE-coded Huffman weights whose stream is too short for its two first states. It lets a match reach past the frame's window to any byte decoded before it, as libzstd's one-shot decoder does, and it does not verify a frame's checksum.
- `Error`, why a frame does not decode. Its `Shorter` variant carries the number of bytes the frame holds, and `Longer` the least number it can hold.
- The `fuzz` feature, which checks the decode loops' invariants for the fuzz target. It adds the `canary` module, with the planted bugs, output fill, and lenient readings that the libzstd differential in `fuzz/` uses. Release builds leave it off.
- `decode_up_to` and `Decoder::decode_up_to`, which decode a frame of at most a given number of bytes. A frame that declares its content size reserves that size. A frame without one, as tor's directory caches send, reserves the bound and decodes once; `decode` answers such a frame with `Error::Shorter` and needs a second decode.
- `Decoder`, which keeps the memory of its tables and literals from one frame to the next, so that each frame after the first allocates only its output. `Decoder::decode` decodes as `decode` does.
