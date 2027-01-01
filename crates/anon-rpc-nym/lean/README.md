# anon-rpc-nym proofs

`anon_rpc_nym_lean` holds the Charon and Aeneas extraction of anon-rpc-nym's wire codecs and the
Lean proofs that the extracted functions meet specifications written from Nym's formats.
`check.sh` extracts the crate, compares the extraction with the committed `AnonRpcNym/Types.lean`
and `AnonRpcNym/Funs.lean`, compiles every module and audits the axioms, through the repository's
Lean harness:

```sh
bash crates/anon-rpc-nym/lean/check.sh
```

`./check.sh --regen` rewrites the extraction and `axioms.expected`.

## Proofs

Every theorem below rests only on `propext`, `Classical.choice` and `Quot.sound`;
`AnonRpcNym/Audit.lean` prints their axioms and audits every declaration of the package.

| Module | Theorem | Statement |
| --- | --- | --- |
| `LtHash` | `add_expanded_spec`, `add_expanded_comm` | Adding an expanded element adds each 16-bit lane modulo 2^16, so additions commute. |
| `LtHash` | `to_bytes_from_bytes`, `from_bytes_to_bytes` | The 2,048-octet little-endian lane encoding round-trips. |
| `Ics23` | `existence_root_spec`, `verify_existence_sound` | The existence proof folds the leaf hash through the inner ops as ICS-23 specifies; `verify_existence` accepts only when the proof meets the spec, carries the given key and value, and folds to the given root. |
| `Fragment` | `from_bytes_bytes`, `bytes_from_bytes` | A fragment id's 5 octets (the big-endian set id, then the position) round-trip. |
| `Fragment` | `pieces_spec`, `padding_left_spec` | `pieces` is the number of 1,604-octet chunks a message and its 1 marker need, or `TooLong` past 51,327 octets; `padding_left` is the zero count that fills the last chunk. |
| `FragmentSplit` | `split_spec`, `padding_left_framed` | `split` hands the callback, in order, piece `i` with the header (set id with the top bit set, total, position `i + 1`, 0) and chunk `i` of message, 1 marker and zeros, and returns the total `pieces` gives; `padding_left` is that zero count. |
| `FragmentJoin` | `parse_spec`, `insert_spec` | `insert` reads a piece's header and, while pieces are missing, records the piece's chunk in its set; with the last piece in, it gives the framed message. |
| `FragmentJoin` | `join_any_order` | A reassembly with no open set, handed the pieces of one set in any order at any times, answers `none` to all but the last and the framed message to the last, which `unpad` turns back into the message. |
| `Sphinx` | `unpad_spec`, `frame_payload_spec`, `unpad_frame_payload` | `frame_payload` writes 16 zeros, the message, a 1 and zeros, and `unpad` of everything after the zeros gives the message back. |
| `SphinxHeader` | `header_total` | `header` returns for every 4-hop route, delay list, destination and generator: it never panics. |
| `Lateness` | `stamp_spec`, `since_spec`, `since_none`, `since_stamp`, `since_stamp_rounding` | A lateness stamp carries the send time in milliseconds modulo 2^31 and the delay in 2 ms units capped at 255; `since` reads none from an unstamped id and, from a stamp, the lateness to within the 1 ms clock and 2 ms delay rounding. |
| `Address` | `from_bytes_concat`, `matches_spec` | A recipient's 96 octets are identity, encryption key and gateway, and `matches` compares exactly those octets. |
| `Address` | `node_address_spec`, `trimmed_node_address` | A node address is its 4- or 16-octet IP and big-endian port padded with zeros to 32 octets, and `trimmed` drops the padding. |

The cryptography stays opaque: the keystream, SHA-256, HKDF, HMAC, the X25519 chain (whose own
extraction proves it) and the generator. A theorem uses only their output lengths and that they
return.
