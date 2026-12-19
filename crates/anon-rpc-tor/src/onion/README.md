# Onion-service client

This module holds the client side of version 3 onion services, sans I/O.
It is transcribed from torspec's `rend-spec` (v3), with Arti 0.49 as the
reference. Arti is also the differential oracle in the fuzz targets. The
circuit state machine that drives these pieces lives elsewhere.

## Modules

| Module    | Spec section                                      | What it does                                                                     |
| --------- | ------------------------------------------------- | -------------------------------------------------------------------------------- |
| `address` | `rend-spec` encoding onion addresses              | Parses `<56 base32 chars>.onion` with its own base32 decoder.                    |
| `keys`    | `rend-spec` deriving keys, key blinding           | Time periods, the blinded key and the subcredential.                             |
| `hsdir`   | `rend-spec` HSDir hash ring                       | Time-period parameters from the consensus, HSDir indexes, ring fetch order.      |
| `netdoc`  | `dir-spec` netdoc meta-format                     | The line parser the three descriptor layers need.                                |
| `base64`  | `dir-spec` objects and base64 arguments           | Strict base64, padded and unpadded, as Arti's `base64ct` decodes it.             |
| `desc`    | `rend-spec` hidden-service descriptor             | The outer document, both encryption layers and the full `decode` pipeline.       |
| `inner`   | `rend-spec` second layer plaintext                | The inner document, its introduction points and their certificates.             |
| `ntor`    | `rend-spec` introduction handshake (hs-ntor)      | The client half of hs-ntor and the INTRODUCE1 encryption.                        |
| `rend`    | `rend-spec` introduction and rendezvous protocol  | INTRODUCE1 assembly, INTRODUCE_ACK statuses and the introduction-point target.   |
| `crypt`   | `rend-spec` encrypting user data                  | The virtual hop: tor1 relay crypto with AES-256-CTR and SHA3-256.                |
| `choose`  | Arti `tor-hsclient` connection logic              | HSDir order, introduction-point order, attempt counts and retry times.           |
| `kind`    | Arti `tor-error` kinds                            | Maps every failure to the name of Arti's `ErrorKind`.                            |

## Choices

- The descriptor layers are parsed by a small netdoc line parser kept in
  this module. When this code was written, the shared tokenizer in
  `src/dir/` had not been committed. It can move onto that tokenizer at
  merge; the fuzz target `onion_desc` checks that the move keeps Arti's
  accept and reject decisions.
- Base32 and base64 are decoded here, not by a shared library. Each
  decoder implements only the strictness rules Arti applies to these
  documents. Both look characters up in a table built at compile time,
  and base64 objects are decoded line by line without first joining the
  lines into a copy.
- The HSDir ring hashes relay indexes four at a time through the
  four-way sponge in `keccak-kmac`, because every index is one SHA3-256
  block over public values. The ring sorts by index and position
  together, which gives the same order as Arti's stable sort by index.
- The address checksum input fits one SHA3-256 block, so it is absorbed
  straight into the Keccak state and permuted once.
- The virtual hop keeps each direction's SHA3-256 digest as a bare
  Keccak state with its offset into the block, and absorbs each cell
  into it directly. A digest permutes a copy of the state. `recognize`
  absorbs the received digest field as zeros without copying the cell,
  and puts the state back only when the digest differs. Each cell costs
  the same Keccak permutations in both clients, so the permutation
  bounds both. On an Apple M5 Max on 2026-12-19, at a load average of
  18 to 21, `cargo +nightly bench --bench onion` measured 1,000 cells
  at 0.96 to 1.04 of Arti's time outbound and 0.96 to 0.98 inbound.
- Key blinding multiplies through `ecc-25519` with non-strict point
  decoding, as Arti does. The blinding factor is clamped and then reduced.
- `decode` checks in Arti's order, so the first failure a descriptor hits
  has the same kind in both clients:
  1. the outer document and its blinded key;
  2. the outer signature;
  3. both encryption layers and client authorization;
  4. the inner document and its certificates;
  5. the validity period and the flow-control parameters.
- Validity ends at the earlier of the outer and inner certificate
  expiries, inclusive.
- Client authorization is never configured, so a descriptor that requires
  it fails with `OnionServiceMissingClientAuth`.
- INTRODUCE1 carries no extensions and is padded to Arti's target length,
  as Arti sends it with `negotiate-extensions` off. Proof-of-work
  parameters are parsed as Arti's stub parses them without `hs-pow-full`.
- The retry logic uses Arti's defaults: six descriptor fetch attempts, six
  introduction and rendezvous attempts, and a 900-second requery interval
  per HSDir.

## Where this client differs from Arti

- An address label longer than 56 characters is refused. Arti decodes it
  and ignores the bytes past the identity, checksum and version. The
  `onion_address` fuzz target asserts that this is the only difference.
- Descriptor and certificate signatures use strict Ed25519 verification,
  one signature at a time, as the crate's `cert` module does everywhere.
  Arti checks the inner document's certificate signatures as one batch,
  which accepts some signatures that strict verification refuses.
- `decode` refuses text longer than 50,000 bytes and text that is not
  UTF-8. Arti applies both limits when it downloads the descriptor.
- `intro_target` can't check the introduction point's identities against
  the network directory, which Arti does to detect impossible identity
  pairs. The caller holds the directory.
- `circuit.rs` extends only to link specifier types it knows, so an
  unknown link specifier type in a descriptor is dropped instead of being
  sent on verbatim.
