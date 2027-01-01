# anon-rpc-nox proofs

`anon_rpc_nox_lean` holds the Charon and Aeneas extraction of anon-rpc-nox's sans-I/O core and the
Lean proofs that the extracted functions meet specifications written from the Nox formats.
`check.sh` extracts the crate, compares the extraction with the committed `AnonRpcNox/Types.lean`
and `AnonRpcNox/Funs.lean`, compiles every module and audits the axioms, through the repository's
Lean harness:

```sh
bash crates/anon-rpc-nox/lean/check.sh
```

`./check.sh --regen` rewrites the extraction and `axioms.expected`.

## Proofs

Every theorem below rests only on `propext`, `Classical.choice` and `Quot.sound`;
`AnonRpcNox/Audit.lean` prints their axioms and audits every declaration of the package.

| Module | Theorem | Statement |
| --- | --- | --- |
| `Receive` | `received_prefix` | From a new tunnel, placing any list of parts cut from one byte string, in any order, with repeats and overlaps, leaves the inbox equal to the first `delivered` octets of that string; `delivered` stays within the string, at most `HELD_MAX` parts are held and the inbox stays within `INBOX_MAX`. |
| `Receive` | `delivered_monotone` | Placing a part never lowers `delivered`. |
| `Bincode` | `read_u8` … `read_option`, `read_variant`, `read_bytes`, `read_string` | Each reader, on the octets its writer emits followed by any rest, returns the written value and leaves exactly the rest. |
| `Bincode` | `length_spec`, `bytes_spec` | A length prefix larger than the octets left is refused, so no reader runs past its input. |
| `Payload` | `request_roundtrip`, `reply_roundtrip` | Decoding an encoded tunnel request or tunnel reply gives the message back. |
| `Payload` | `forward_roundtrip`, `service_roundtrip` | An encoded forward fragment, followed by any zeros up to the body size, decodes as that fragment; an encoded service response decodes as its request id and fragment. |
| `Payload` | `decode_request_total`, `decode_reply_total`, `decode_service_total`, `decode_relayer_total`, `surbs_len_spec` | The decoders return on every input, and the SURB count they split off lies within the input. |
| `Claim` | `read_batch_spec`, `next_item_spec`, `batch_items_bounded` | A batch declares at most `IDS_MAX` items, each item read leaves a suffix of the body, and reading a batch yields at most `IDS_MAX` items. |
| `Claim` | `batch_roundtrip` | A body laid out as the version, the big-endian count and the items reads back as those items. |
| `Claim` | `parse_reply_id_spec` | `reply-0-` followed by the lowercase hex of an id parses to that id. |
| `Sphinx` | `unpad_padded`, `unpad_inverse` | On a body that is a message, the 0x80 marker and zeros, unpadding returns the message length; any body unpadding accepts is the first that many octets, the marker and zeros. |
| `Sphinx` | `filler_spec` | The filler returns for every secret list and spans at most three 128-octet shifts, so the routing block's slices stay in range. |
| `Sphinx` | `relay_routing_total`, `final_routing_total` | Building a relay block never panics; building the final block never panics given a filler within the 400-octet block and an entropy source that returns. |
| `Sphinx` | `xor_into_total`, `copy_into_total` | The keystream XOR and the block copy never panic. |
| `Abi` | `word_spec`, `word_u64_spec` | A word is the 32 octets at its offset, and a word past the data is refused; a `u64` word is its big-endian last 8 octets, and a word with a nonzero octet before them is refused. |
| `Abi` | `dynamic_string_spec` | When a string decodes, its head's offset is word-aligned, its length word lies in the data, and the length is at most `STRING_MAX` with the padded tail inside the data: any other offset or length is refused. |
| `Abi` | `decode_profile_spec`, `decode_u64_spec`, `decode_bytes32_spec`, `decode_u8_spec` | Decoding a profile never panics and refuses data shorter than its nine head words; a `u8`, `u64` or `bytes32` return value of any length but 32 is refused, and the value read is the one the word holds. |
| `Route` | `usable_spec`, `contains_eq` | A member is usable for a layer when it is eligible and in that layer, the exit layer also needs a tunnel and the entry layer an ingress host; the avoid list holds exactly its entries. |
| `Route` | `pick_spec`, `pick_or_any_spec` | A pick is a usable member off the avoid list; the fallback pick is a usable member, off the list unless every usable member is on it; no pick comes back only when no member is usable. |
| `Route` | `choose_exit_spec`, `choose_gateway_spec` | The exit is such a member of the exit layer, and the choice fails only when no member qualifies; a gateway route keeps the exit it was given, and its entry and mixes are such members of their layers, the return mix possibly repeating the outbound mix. |

Preconditions: `dynamic_string_spec` and `decode_profile_spec` take data of at most
`isize::MAX` octets, as every Rust slice is; the route theorems take ingress URLs whose octets fit a
`usize`, as every `String`'s do; `final_routing_total` takes an entropy source that returns.

The cryptography stays opaque: the keystream, SHA-256, the key derivation, X25519, BLAKE3,
ChaCha20-Poly1305, KMAC, HMAC and the generator, and so do the URL host parser, the inbox append
and the SURB decoder. A theorem uses only their output lengths and that they return.

Not proved: `build_header` is not extracted (it takes `dyn Entropy` and an `Option<&mut>`, and the
body runs Lioness); the padding side of a reply is sealed by the relay code outside the extraction,
so the padding theorems state the format directly; `write_batch` borrows nested slices Aeneas does
not translate; `encode_profile` is extracted but has no round-trip theorem; the public `Writer`
methods and the `encode` wrappers only call the proved `put_*` writers and encoders.
