/-
The types the extraction leaves external, declared by hand. `check.sh` fails when the extraction
needs any other.
- `rng::Drbg` is the crate's deterministic generator. `check.sh` keeps the `rng` module opaque,
  because its state is AES-CTR and SHAKE256 readers from other crates, so the type is declared
  here without its fields: a proof about a caller can't depend on what the generator holds.
- `ct_choice.choice.Choice` is the one ct-choice's own extraction declares (`Ct.Types`), so
  ct-choice's theorems apply to it.
- `sha1::Sha1` and `aes_gcm::ctr::Ctr` stay opaque to Charon: the relay cell crypto is proved
  over any hash and any keystream, not over SHA-1 and AES. Each is modeled by what a caller can
  observe of it. A hash state is a hash function with the octets fed to it so far; a counter-mode
  cipher is a keystream with the count of octets used so far. Each state carries its own function,
  so a theorem about every state holds for every hash and every keystream.
- `aes_gcm::block::Aes128Dec` and `aes_gcm::polyval::Uhf` are the CGO layer's block cipher
  and universal hash. `ClientCrypt` holds its CGO layers beside its tor1 layers, so the extraction
  reaches them, but no extracted function calls them; they're declared without fields.
-/
module
public import Aeneas
public import Ct.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace anon_rpc_tor

@[rust_type "anon_rpc_tor::rng::Drbg"]
opaque rng.Drbg : Type

end anon_rpc_tor

@[rust_type "aes_gcm::block::Aes128Dec"]
opaque aes_gcm.block.Aes128Dec : Type

@[rust_type "aes_gcm::polyval::Uhf"]
opaque aes_gcm.polyval.Uhf (N : Std.Usize) : Type

/-- `sha1::Sha1`: `finalize` returns `hash` of the values of the octets in `absorbed`, every
octet `update` has taken since `new`. -/
@[rust_type "sha1::Sha1"]
structure sha1.Sha1 where
  hash : List Nat → Std.Array Std.U8 20#usize
  absorbed : List Std.U8

/-- `aes_gcm::ctr::Ctr<ROUND_KEYS>`, AES-128 for 11 round keys and AES-256 for 15: `apply` adds
the keystream octets from position `used` on to its argument and moves `used` past them. -/
@[rust_type "aes_gcm::ctr::Ctr"]
structure aes_gcm.ctr.Ctr (ROUND_KEYS : Std.Usize) where
  keystream : Nat → Std.U8
  used : Nat
