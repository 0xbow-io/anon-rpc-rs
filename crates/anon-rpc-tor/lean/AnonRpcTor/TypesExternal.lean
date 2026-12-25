/-
The types the extraction leaves external. `check.sh` fails when the extraction
needs any other.
- `rng::Drbg` is the crate's deterministic generator. `check.sh` keeps the `rng` module opaque,
  because its state is AES-CTR and SHAKE256 readers from other crates, so the type is declared
  here without its fields: a proof about a caller can't depend on what the generator holds.
- `ct_choice.choice.Choice` is the one ct-choice's own extraction declares (`Ct.Types`), so
  ct-choice's theorems apply to it.
- The other crates' types are their own extractions' (SHA-1, AES and POLYVAL, Keccak, SHA-256 and
  HMAC, X25519, Ed25519, RSA, X.509, base64), imported, so their theorems apply to them.
- `AnonRpcTor/External/*Types.lean` declare the rest, one module per group of functions.
-/
module
public import Aeneas
public import Ct.Types
public import Sha1.Types
public import AesGcm.Types
public import KeccakKmac.Types
public import Sha2Hmac.Types
public import X25519.Types
public import Ed25519.Types
public import RsaVerify.Types
public import X509Verify.Types
public import CtBase64.Types
public import AnonRpcTor.External.AuthTypes
public import AnonRpcTor.External.CgoTypes
public import AnonRpcTor.External.CommonTypes
public import AnonRpcTor.External.DirTypes
public import AnonRpcTor.External.FlowTypes
public import AnonRpcTor.External.OnionTypes
@[expose] public section
open Aeneas Aeneas.Std Result

namespace anon_rpc_tor

@[rust_type "anon_rpc_tor::rng::Drbg"]
opaque rng.Drbg : Type

end anon_rpc_tor
