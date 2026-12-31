# dir

The Nym client's directory. It fetches the signed directory from the Nym API signers and the chain RPC, checks it, and returns the rewarded nodes with their keys, addresses, ports and scores. It does no I/O. The driver carries out each `Request` and feeds back each `Response`, with the body already decompressed.

## Trust rule

The client uses a directory only when every one of these holds:

- 2 of the 3 pinned signers in `config::MAINNET` signed the same directory snapshot, and 2 of them signed the same performance snapshot. Signatures are ed25519 `verify_strict` over the snapshot payload: the domain tag `nym-directory-digest-snapshot-v1`, then the chain id, contract, height, app hash, accumulator and node identities hash.
- Every record page, summed into the LtHash16 accumulator, equals the signed accumulator.
- The node identities hash to the signed `node_identities_hash`.
- The performance records sum to the signed performance accumulator.
- `active_roles`, the five `roles` entries, `roles_metadata`, `key_rot_state` and the current interval are proved with ICS23 against the snapshot's `app_hash` at the snapshot's height. Each proof has two ops: IAVL from the key to the wasm store root, then Tendermint from `wasm` to `app_hash`.
- The role lists match the counts in `roles_metadata`. The metadata says the set is fully assigned, and its epoch is the interval's epoch.
- The clock is inside the validity window.

If any of these fails, the result is an error of one of four kinds: `DirectoryUnavailable`, `DirectoryUntrusted`, `DirectoryStale` or `ClockSkew`. See `error::DirError::kind`. There is no unsigned fallback. A snapshot older than the one held fails as `DirectoryStale`. A snapshot at the same height returns `Next::Current`, so the client keeps the directory it has.

## Flow

`refresh::Quorum::start` asks each signer for its latest directory and performance snapshot.

- If the signers answer with different heights, the quorum asks each signer for the snapshot at each height it lacks. It does this for one round only.
- `Quorum::finish` gives `Next::Fetch`. That fetches record page 0, the identities, score page 0, and the proofs for `active_roles`, `key_rot_state` and the interval.
  - Page 0 gives the total, so the rest of the pages follow it.
  - `active_roles` gives the bucket, so `roles_metadata` and the five role lists follow it.

Bulk parts come first from a quorum signer that serves gzip, because `nym-api-signer-1` and `-2` answer uncompressed (243 KB against 131 KB for page 0). A failed or wrong part moves to the next signer. Each part has its own source, and a page that fails rolls the accumulator back. Proofs retry up to `PROOF_TRIES_MAX` times.

`Fetch::finish(now)` builds the `Directory`. It keeps only rewarded nodes that have this rotation's Sphinx key, an identity and node information. On the live capture that is 239 of 240: node 1797 has no `node_information` record.

## Records

Pages are JSON with base64 protobuf values. The JSON reader in `json.rs` and the protobuf reader in `proto.rs` are bounded and iterative.

- Every record goes into the accumulator.
- The reader keeps `sphinx_key`, `node_information` and `mixnet_service_providers`, and decodes them in `payload.rs` with prost's merge rules: an embedded message merges, and the last scalar wins.
- The IPR address is the 96-byte recipient in `mixnet_service_providers` field 2. It is kept for exits only.

The client does not check each node record's own ed25519 signature, which upstream uses only to set a `verified` flag. The contract checks that signature when a record is written, and the accumulator commits to the signature bytes.

A duplicated record cannot pass. `RECORDS_MAX` is below 2^16, so no multiset of honest leaves wraps a lane back to the signed sum.

## Epochs and refresh

- Rotation = (epoch − `initial_epoch_id`) / `validity_epochs`, from the proved `key_rot_state`.
- A directory is valid from `CLOCK_SKEW_MAX_S` before the epoch start until one epoch after the epoch ends.
- Refresh is due `REFRESH_DELAY_S` after the epoch ends. A failed refresh retries after `REFRESH_RETRY_S`.
- A clock behind the epoch start by more than the skew allowance is `ClockSkew`. A clock past the window is `DirectoryStale`.

## Cache

`cache::encode` and `cache::decode` hold the rewarded directory. The format is magic, a u16 version, a u32 length, the body and a BLAKE3 checksum of the body.

- Decode accepts only canonical bytes. The fuzz target checks that `encode(decode(b)) == b`.
- A different version is `CacheVersion`. Any other fault is `CacheDamaged`.
- The live directory encodes to 41,605 bytes.

## Scores

The official client filters on `performance.round_to_integer() >= 50`, which floors 100 × score, using the unsigned nym-api scores. It picks hops uniformly within each layer. This client uses the performance contract's signed scores with the same floor and threshold.

Live comparison at one moment on the 240-node rewarded set: 237 nodes pass or fail the same way. Exits 3466, 3467 and 3473 score 0.95 from the API but 0.48 from the contract, so this client drops them. Among all candidates, 16 of 626 entry gateways and 16 of 619 exit gateways differ, and one entry gateway has no contract score. nym-api's `contract-divergence` route listed 43 divergent nodes.

## IPR exits

The official SDK takes IPR addresses from the unsigned described-nodes route, which is 393 KB gzipped. It considers every exit-assigned node with the `exit_ipr` role and a v9-capable version, weighted by performance. This client takes the address from the signed record. For all 100 rewarded exits it equals the described address. Exits outside the rewarded set are not used.

## Divergences from the oracles

- ICS23: `ics23::decode_commitment` accepts only an `Exist` proof. It rejects batch, compressed and non-existence proofs, a repeated singular field, and paths deeper than `PROOF_PATH_DEPTH_MAX`. ics23 0.12 accepts these.
- Protobuf: the reader rejects groups, which prost skips. It also rejects a map field whose wire type is not length-delimited; prost reads such a field as length-delimited whatever the wire type says.
- JSON: object keys must be unescaped. A key with an escape is malformed.

## Checks

| Check | Command |
| --- | --- |
| Known answer and dishonest-directory cases with canaries | `dir_replay oracle/dir_vectors/27266600 oracle/dir_vectors/27266500` from the oracle workspace |
| Payload decoders against prost | `cargo +nightly fuzz run dir_payload` |
| Proofs against ics23 0.12, both specs | `cargo +nightly fuzz run dir_ics23` |
| LtHash16 against upstream BLAKE3 | `cargo +nightly fuzz run dir_lthash` |
| Pages and identities against serde_json, cache canonical form, snapshot and ABCI parsers | `cargo +nightly fuzz run dir_records` |

The known answer for the capture at height 27266600 is 239 nodes, rotation 540 and epoch 36167. These were derived from the raw capture without this code. It also includes the BLAKE3 digest of the cache encoding, which this code produced.

Cases in `oracle/src/dir_replay.rs`, each with the error it must give:

| Case | Expected |
| --- | --- |
| Honest | directory |
| One signer lies | directory, from the other two |
| Liar and a silent signer, or two signers split | `SignersDisagree` |
| Two signers silent | `SignersSilent` |
| Two signers sign the same lie | `Accumulator(Records)` |
| Two forged signatures | `NoQuorum` |
| Signers at three heights | directory, at the common height |
| One source drops a row | directory, from the next source |
| Every source drops, changes or replays a record | `Accumulator(Records)` |
| Identity swapped | `NodeIdentitiesHash` |
| Sphinx key withdrawn, re-signed | directory without that node |
| Score changed | `Accumulator(PerformanceRecords)` |
| Role list from another height | `Proof { Role(n), RootMismatch }` |
| Proof labelled with another height | `HeightMismatch(Proof)` |
| Older than held | `OlderThanHeld` |
| Clock behind, clock past the window | `ClockBehind`, `Expired` |

Each canary in `sim.rs` breaks one check, and at least one case must catch it.

## Measurements

These are on an Apple M5 Max, one core, release build, using the live capture of 5,355 records and 1,178 identities.

- Cold parse and verification of records and identities: 6.3 to 7.5 ms with libs/blake's BLAKE3, against the probe's 11 ms. With the official `blake3` 1.8.2 the same code took 10.4 to 11.1 ms. BLAKE3 XOF expansion is most of the cost: 8.6 ms of it with the official crate.
- Proofs: 0.3 to 1.1 ms for all nine. Scores: 0.8 to 1.5 ms for 914 rows.
- Cold transfer is 1.47 MB of gzipped record pages, 45 KB of identities, 24 KB of proofs and about 20 KB of snapshots. Record values are base64 of random keys and signatures, so gzip saves little. The pages come first from the signer that gzips.
