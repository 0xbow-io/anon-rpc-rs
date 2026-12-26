/-
The floor's headline theorems, carried over to the armv7 extractions
(`TlsClientFloor.Armv7.Transport`). Later theorems carry by adding their names to the list.
-/
import TlsClientFloor.Armv7.Transport
import TlsClientFloor.Proofs.Shipped
import TlsClientFloor.Proofs.Public
import TlsClientFloor.Proofs.Dual12
import TlsClientFloor.Proofs.Link
import TlsClientFloor.Proofs.Sent
import AesGcm.Proofs.Armv7Gcm
import Chacha20Poly1305.Proofs.Armv7Aead
import EccP256.Proofs.Armv7Carried
import EccP384.Proofs.Armv7Carried
import X25519.Armv7.Proofs.CarryOver
import Ed25519.Armv7.Proofs.CarryOver
import RsaVerify.Proofs.Armv7Carried
import RsaVerify.Proofs.Armv7Carry
import Sha2Hmac.Proofs.Armv7
import MlKemCrate.Proofs.Armv7
import MlDsaVerify.Proofs.Armv7
import X509Verify.Proofs.Armv7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_floor_armv7 TlsClientFloor.shipped TlsClientFloor.shipped_public
  TlsClientFloor.shipped_dual TlsClientFloor.started_err TlsClientFloor.begun_err
  TlsClientFloor.begun_ok TlsClientFloor.shipped_link
  TlsClientFloor.shipped_dual_sent

/-- **The shipped client authenticates its server, on armv7** (`TlsClientFloor.shipped`, for the
armv7 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.Armv7.shipped

/-- **The shipped client authenticates its server through `versions::Client`, on armv7**
(`TlsClientFloor.shipped_public`, for the armv7 extractions), with the host's premises and no
others. -/
add_decl_doc TlsClientFloor.Armv7.shipped_public

/-- **The shipped client with TLS 1.2 authenticates its server, on armv7**
(`TlsClientFloor.shipped_dual`, for the armv7 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.Armv7.shipped_dual

/-- `Client::new` over `Floor<E>` fails only with `Config` or `Provider`, on armv7
(`TlsClientFloor.started_err`, for the armv7 extractions). -/
add_decl_doc TlsClientFloor.Armv7.started_err

/-- `Client::with_tls12` over `Floor<E>` fails only with `Config` or `Provider`, on armv7
(`TlsClientFloor.begun_err`, for the armv7 extractions). -/
add_decl_doc TlsClientFloor.Armv7.begun_err

/-- `Client::with_tls12` over `Floor<E>` gives a client on a configuration that meets none of
`ConfigWhy`'s conditions, on armv7 (`TlsClientFloor.begun_ok`, for the armv7 extractions). -/
add_decl_doc TlsClientFloor.Armv7.begun_ok

/-- **The shipped link client authenticates its server, on armv7** (`TlsClientFloor.shipped_link`,
for the armv7 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.Armv7.shipped_link

/-- **The shipped dual client's first flight, on armv7** (`TlsClientFloor.shipped_dual_sent`, for the
armv7 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.Armv7.shipped_dual_sent
