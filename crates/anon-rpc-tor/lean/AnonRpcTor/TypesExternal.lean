/-
The types the extraction leaves external, declared by hand. `check.sh` fails when the extraction
needs any other.
- `rng::Drbg` is the crate's deterministic generator. `check.sh` keeps the `rng` module opaque,
  because its state is AES-CTR and SHAKE256 readers from other crates, so the type is declared
  here without its fields: a proof about a caller can't depend on what the generator holds.
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

namespace anon_rpc_tor

@[rust_type "anon_rpc_tor::rng::Drbg"]
opaque rng.Drbg : Type

end anon_rpc_tor
