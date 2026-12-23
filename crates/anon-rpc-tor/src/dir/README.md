# Directory documents

The `dir` module parses and checks the three Tor directory documents a client needs to build circuits: directory authority key certificates, the microdescriptor consensus and microdescriptors. It also holds the directory authorities and fallback directories a client starts from. The module is `no_std` with `alloc` and sans-I/O. The caller passes in the documents' text and the current time as `now_s`, in seconds after the Unix epoch.

```rust
use anon_rpc_tor::dir::{Consensus, authcerts, microdescs};

let certs: Vec<_> = authcerts(certs_text)
    .filter_map(|document| document.parsed.ok()?.verify(now_s).ok())
    .collect();
let consensus = Consensus::parse(consensus_text)?;
consensus.verify(&certs, now_s)?;
for document in microdescs(microdescs_text) {
    let digest = anon_rpc_tor::dir::microdesc_digest(document.text);
    // Keep the microdescriptor if a relay's `md_digest` equals `digest`.
}
```

## Specifications

| Module | Specification |
|---|---|
| `lex` | dir-spec, "netdoc" meta-format: items, keywords, arguments and objects |
| `authcert` | dir-spec, "Creating key certificates" |
| `consensus` | dir-spec, "Network status document format", the microdescriptor flavor |
| `microdesc` | dir-spec, "Contents of a microdescriptor" |
| `protover` | dir-spec, "Subprotocol versioning" |

Where the specification and Arti differ, the module does what Arti 0.49 does, because Arti's `tor-netdoc` 0.49 is the parser the fuzz targets compare against. Arti's netdoc parser in `tor-netdoc` 0.49 is the `parse2` module, which `tor-dirmgr` 0.49 uses for all three documents.

## Checks

- Authority certificates: the fingerprint must be one of the trusted authority identities, and the SHA-1 digest of the identity key must equal it. The signing key must sign the cross-certificate over the fingerprint, and the identity key must sign the SHA-1 digest of the certificate. A certificate is valid from one day before `dir-key-published` through three days after `dir-key-expires`, as in `tor-dirmgr`.
- Consensus: each signature must come from a trusted authority whose verified certificate has the matching signing key. More than half of the nine authorities must sign. Signatures from unknown authorities, with unknown digest algorithms or without a certificate are skipped, as Arti skips them. A consensus is valid from one day before `valid-after` minus the distribution delay through three days after `valid-until`, the tolerances `tor-dirmgr` uses.
- Microdescriptors: a microdescriptor belongs to a relay when the SHA-256 digest of its text equals that relay's `m` line. The parser doesn't check this, because a microdescriptor doesn't name its relay.

## Refusals where Arti accepts

The module refuses some inputs that Arti 0.49 accepts. Each refusal has its own `ParseError` variant, and the fuzz targets excuse exactly these variants:

- `TooLarge`: a consensus longer than 16 MiB, or a multi-document input longer than 64 MiB. The real consensus is a fraction of the first limit. The second limit matches the unpacked size the browser bundle allows, and exceeds the whole microdescriptor text of every fixture set; the largest is 39 MB.
- `TooMany`: a list longer than its named bound in `mod.rs`. The bounds cover relays, authority entries, signatures, known flags, parameters, versions, unknown protocols, addresses per relay, family identifiers and port ranges. Every bound exceeds what the real documents carry, and none of them allocates from a length the peer sends.
- `RelaysOutOfOrder`: the routers of a consensus must be in strictly ascending order of RSA identity, as dir-spec requires. Arti doesn't check the order. The order lets `Consensus::relay` look a relay up by binary search.

The module accepts nothing that Arti refuses.

## Sources

`fallback.rs` holds the nine directory authorities and the 200 fallback directories of `tor-dircommon` 0.49.0, from its `src/authority.rs` and `data/fallback_dirs.rs`. The fallback list is the one generated on 28 October 2026, and `FALLBACK_DIRS_SOURCE` and `FALLBACK_DIRS_GENERATED` record its crate and its "Generated on" line. `fixtures/gen-directory-tables.py` generates the file from that crate's source:

```sh
python3 -I fixtures/gen-directory-tables.py \
  ~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/tor-dircommon-0.49.0 \
  > src/dir/fallback.rs
cargo fmt -p anon-rpc-tor
```

The fuzz targets assert that the tables equal Arti's.

## Base64

Netdoc objects use padded base64 and some arguments use unpadded base64. The module decodes both with the ct library's `ct-base64`. `decode_padding_optional` reads arguments the way Arti's `B64` does, padded when the length is a multiple of four and unpadded otherwise. Objects lose their newlines and then decode as padded base64, as in Arti. Before decoding a fixed-length argument, the module refuses text longer than that length's encoding.

## Benchmark

`bench` is a separate cargo workspace that times this module and Arti's `tor-netdoc` 0.49 on the fixtures and counts each one's peak heap. It covers the tokenizer, authority certificates, the consensus with its signature checks, and microdescriptors with their digests. Two rows time a refresh: `refresh reparse` builds the relay view from the consensus and the microdescriptor text, and `refresh adopt` takes the microdescriptors from a view already built. `dir refresh <reparse|adopt> <iterations>` runs one of them alone, to count its instructions. `warm start ours` runs the client from the stored fixture files to its first connection, and `dir warm <iterations>` runs it alone. Arti doesn't build for wasm32, so the wasm32 run times this module alone.

```sh
cd crates/anon-rpc-tor/bench
cargo run --release --bin dir
cargo build --release --target wasm32-wasip1
node ../../../libs/sha2/scripts/wasi_run.mjs target/wasm32-wasip1/release/dir.wasm
```

The `encoding` binary in the same workspace decodes the consensus and the microdescriptors through `decode_dir_response` in each encoding a directory cache can send. It compares them with the decoders Arti 0.49 ran at `12ac10eb`: `zstd` 0.14.5, `liblzma` 0.4.9 and zlib-rs 0.6.9 through flate2. It recompresses the fixtures with zstd at level 9, near the 786,715 bytes a cache served for a consensus of the same size, and with zlib and xz at their highest levels. It reports times and peak heap. Given a document, an encoding, a side and a count, it decodes that many times for `/usr/bin/time -l` to count instructions:

```sh
cargo run --release --bin encoding
/usr/bin/time -l target/release/encoding consensus x-zstd ours 20
```

On 20 December 2026, at load averages from 17 to 34, built at `opt-level` 3, the instructions and peak heap per decode were:

| Document | Encoding | Body bytes | Ours | Arti's decoder | Peak heap, ours | Peak heap, Arti's |
| --- | --- | --- | --- | --- | --- | --- |
| Consensus | `x-zstd` | 786,289 | 14,511,709 | 16,321,899 | 3,654,125 | 6,422,531 |
| Consensus | `deflate` | 872,818 | 29,782,789 | 30,519,561 | 6,291,456 | 6,371,712 |
| Consensus | `x-tor-lzma` | 756,436 | refused | 205,881,618 | | 6,299,648 |
| Microdescriptors | `x-zstd` | 715,743 | 11,716,707 | 15,399,307 | 4,851,789 | 12,713,987 |
| Microdescriptors | `deflate` | 850,938 | 30,440,574 | 32,934,457 | 12,582,912 | 12,663,168 |

Built at `z`, the decoders take 93 and 97 million instructions for zstd and 67 and 73 million for deflate, against 39 and 45, and 46 and 48, for Arti's. `inflate-decoder`, `zstd-decoder` and this crate need `opt-level = 3` in the release profile.

`Lexer` is public so the benchmark can time the tokenizer alone. The tokenizer finds each line once and reads the keyword in one pass over its bytes. The consensus parser counts the router lines in the text before it reads them, so the relay list is allocated once, at most `RELAYS_MAX` entries.

## Fixtures

`fixtures/dir-2026-12-19` holds a microdescriptor consensus, the authority certificates and the microdescriptors that consensus names, fetched on 19 December 2026 from the directory port of an authority, and compressed with zstd. `SHA256SUMS` lists the digests of the decompressed files. `fixtures/fetch-microdescs.py` fetched the microdescriptors.

`fixtures/dir-2026-09-15`, `fixtures/dir-2026-03-15` and `fixtures/dir-2025-09-15` hold the same three files for the 12:00 UTC consensus of each date, taken from Tor's CollecTor archive. `fixtures/trim-collector.py` built them: it keeps the certificates that signed the consensus and only the microdescriptors the consensus lists. Each `SHA256SUMS` gives the archive URLs with their digests, then lists the digests of the decompressed files. These older sets carry the legacy `family` line and the RSA `onion-key`, and their whole microdescriptor text exceeds 32 MiB. One of their signers, bastet, has left the authority list, so its certificate is untrusted.

The known-answer checks in `tests/dir_known_answers.rs` run on every fixture set. They verify each real consensus with its real certificates inside its lifetime and refuse it outside, after a changed byte, and with four signatures. They also check that an RSA key with an even modulus is refused, as Arti refuses it, and that every microdescriptor's digest names a relay of the consensus.
