# Onion-service client

This module holds the client side of version 3 onion services, sans I/O.
It is transcribed from torspec's `rend-spec` (v3), with Arti 0.49 as the
reference. Arti is also the differential oracle in the fuzz targets. The
client's `onion` module drives these pieces.

## Modules

| Module    | Spec section                                      | What it does                                                                     |
| --------- | ------------------------------------------------- | -------------------------------------------------------------------------------- |
| `address` | `rend-spec` encoding onion addresses              | Parses `<56 base32 chars>.onion` with its own base32 decoder.                    |
| `keys`    | `rend-spec` deriving keys, key blinding           | Time periods, the blinded key and the subcredential.                             |
| `hsdir`   | `rend-spec` HSDir hash ring                       | Time-period parameters from the consensus, HSDir indexes, ring fetch order.      |
| `rules`   | `dir-spec` netdoc meta-format                     | Keywords, objects and item rules for the three descriptor layers.                |
| `desc`    | `rend-spec` hidden-service descriptor             | The outer document, both encryption layers and the full `decode` pipeline.       |
| `inner`   | `rend-spec` second layer plaintext                | The inner document, its introduction points and their certificates.             |
| `ntor`    | `rend-spec` introduction handshake (hs-ntor)      | The client half of hs-ntor and the INTRODUCE1 encryption.                        |
| `rend`    | `rend-spec` introduction and rendezvous protocol  | INTRODUCE1 assembly, INTRODUCE_ACK statuses and the introduction-point target.   |
| `crypt`   | `rend-spec` encrypting user data                  | The virtual hop: tor1 relay crypto with AES-256-CTR and SHA3-256.                |
| `choose`  | Arti `tor-hsclient` connection logic              | HSDir order, introduction-point order, attempt counts and retry times.           |
| `kind`    | Arti `tor-error` kinds                            | Maps every failure to the name of Arti's `ErrorKind`.                            |

## Choices

- The descriptor layers split lines and find objects with the
  directory module's tokenizer, `dir::Lexer`. Arti parses descriptors
  with its older tokenizer, not the one its directory documents use. So
  `rules` applies that tokenizer's rules on top of the lines: no byte
  order mark, NUL or unterminated last line, and the `opt` prefix.
  Keywords hold letters, digits and hyphens with no length limit, object
  tags are made of keywords, and object lines hold base64 characters.
  The fuzz target `onion_desc` checks that the layers keep Arti's accept
  and refuse decisions.
- Base64 decodes with the ct library's `ct-base64`, as the directory
  module does. Arguments decode with `decode_padding_optional`, padded
  when the length is a multiple of four and unpadded otherwise, as
  Arti's `B64` does. Objects lose their newlines and decode as padded
  base64. A fixed-length argument longer than that length's encoding is
  refused before decoding. Base32 is decoded in `address`, because
  only onion addresses use it.
- The descriptor signing key certifies every introduction-point key, so
  `inner` decompresses it once. The encryption key's Edwards form is
  compared with the certificate's subject, which `inner` has already
  decompressed.
- The HSDir ring hashes relay indexes four at a time through the
  four-way sponge in `keccak-kmac`, because every index is one SHA3-256
  block over public values. The ring sorts by index and position
  together, which gives the same order as Arti's stable sort by index.
  The ring holds the relays flagged HSDir that have a microdescriptor and
  no `NoEdConsensus` flag, the relays Arti's ring holds. The
  `onion_choose` fuzz target compares the HSDirs a fetch tries with
  tor-netdir's `hs_dirs_download` across shared random values, time
  periods, replica counts and spreads.
- The address checksum input fits one SHA3-256 block, so it is absorbed
  straight into the Keccak state and permuted once.
- The virtual hop keeps each direction's SHA3-256 digest as a bare
  Keccak state with its offset into the block, and absorbs each cell
  into it directly. A digest permutes a copy of the state. `recognize`
  absorbs the received digest field as zeros without copying the cell,
  and puts the state back only when the digest differs. Each cell costs
  the same Keccak permutations in both clients, so the permutation
  bounds both. `ClientCrypt::push_virtual` adds the virtual hop as the
  circuit's last layer, after which the circuit can't be extended. The
  `onion_crypt` fuzz target runs a three-hop circuit with the virtual hop
  through `ClientCrypt` against tor-proto's relay layers. On an Apple M5
  Max on 2026-12-19, at a load average of 18 to 21, `cargo +nightly bench
  --bench onion` measured 1,000 cells at 0.96 to 1.04 of Arti's time
  outbound and 0.96 to 0.98 inbound.
- Key blinding multiplies through `ecc-25519` with non-strict point
  decoding, as Arti does. The blinding factor is clamped and then reduced.
- `decode` checks in Arti's order, so the first failure a descriptor hits
  has the same kind in both clients:
  1. the outer document and its blinded key;
  2. the outer signature;
  3. both encryption layers and client authorization;
  4. the inner document and its certificates;
  5. the validity period and the flow-control parameters.
- Only `Outer::verify` returns a `VerifiedOuter`, and both encryption
  layers decrypt through one, so no code can decrypt a descriptor whose
  outer signature it hasn't checked.
- Validity ends at the earlier of the outer and inner certificate
  expiries, inclusive.
- Client authorization is never configured, so a descriptor that requires
  it fails with `OnionServiceMissingClientAuth`.
- `intro_target` keeps every link specifier of an introduction point in
  the descriptor's order, an unknown type as
  `LinkSpecifier::Unrecognized` with its bytes, so the EXTEND2 to it
  carries them as the descriptor gave them, as Arti's does. The `relay`
  fuzz target compares the EXTEND2 bytes with Arti's.
- INTRODUCE1 carries no extensions and is padded to Arti's target length,
  as Arti sends it with `negotiate-extensions` off. Proof-of-work
  parameters are parsed as Arti's stub parses them without `hs-pow-full`.
- `HsNtorClient::encrypt` consumes the client and returns `HsNtorSent`,
  the only type that can `finish` the handshake, so RENDEZVOUS2 can't be
  read before INTRODUCE1 is sent.
- The retry logic uses Arti's defaults: six descriptor fetch attempts, six
  introduction and rendezvous attempts, and a 900-second requery interval
  per HSDir. `RetryTime` orders as Arti's `LooseCmpRetryTime` does, which
  `onion_choose` checks.
- `intro_target` checks only the link specifiers. The client then looks
  the identities up with `Directory::lookup`, which answers as Arti's
  `by_ids_detailed` does. An introduction point whose identities name two
  relays, or a relay with a different identity, is unusable and never
  tried. A listed relay's `Relay` protocols pick the handshake, and an
  unlisted one gets the consensus's required relay protocols, as Arti's
  `circ_target_from_verbatim_linkspecs` does. `onion_choose` compares the
  lookup and the usable verdict with Arti's.

## Where this client differs from Arti

- An address label longer than 56 characters is refused. Arti decodes it
  and ignores the bytes past the identity, checksum and version. The
  `onion_address` fuzz target asserts that this is the only difference.
- Descriptor and certificate signatures use strict Ed25519 verification,
  one signature at a time, as the crate's `cert` module does everywhere.
  Arti checks the inner document's certificate signatures as one batch,
  which accepts some signatures that strict verification refuses.
- `decode` refuses text longer than 50,000 bytes and text that is not
  UTF-8, and `decode_within` takes the length limit from the caller. The
  client passes the consensus parameter `HSV3MaxDescriptorSize`, at least
  1 and 50,000 when the consensus omits it, as Arti does. Arti applies
  both limits when it downloads the descriptor.
