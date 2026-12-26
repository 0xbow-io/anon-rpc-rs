/-
The floor's headline theorems, carried over to the i686 extractions
(`TlsClientFloor.I686.Transport`). Later theorems carry by adding their names to the list.
-/
import TlsClientFloor.I686.Transport
import TlsClientFloor.Proofs.Shipped
import TlsClientFloor.Proofs.Public
import TlsClientFloor.Proofs.Dual12
import TlsClientFloor.Proofs.Link
import TlsClientFloor.Proofs.Sent
import AesGcm.Proofs.I686Gcm
import Chacha20Poly1305.Proofs.I686Aead
import EccP256.Proofs.I686Carried
import EccP384.Proofs.I686Carried
import X25519.I686.Proofs.CarryOver
import Ed25519.I686.Proofs.CarryOver
import RsaVerify.Proofs.I686Carried
import RsaVerify.Proofs.I686Carry
import Sha2Hmac.Proofs.I686
import MlKemCrate.Proofs.I686
import MlDsaVerify.Proofs.I686
import X509Verify.Proofs.I686

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_floor_i686 TlsClientFloor.shipped TlsClientFloor.shipped_public
  TlsClientFloor.shipped_dual TlsClientFloor.started_err TlsClientFloor.begun_err
  TlsClientFloor.begun_ok TlsClientFloor.shipped_link
  TlsClientFloor.shipped_dual_sent

/-- **The shipped client authenticates its server, on i686** (`TlsClientFloor.shipped`, for the
i686 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.I686.shipped

/-- **The shipped client authenticates its server through `versions::Client`, on i686**
(`TlsClientFloor.shipped_public`, for the i686 extractions), with the host's premises and no
others. -/
add_decl_doc TlsClientFloor.I686.shipped_public

/-- **The shipped client with TLS 1.2 authenticates its server, on i686**
(`TlsClientFloor.shipped_dual`, for the i686 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.I686.shipped_dual

/-- `Client::new` over `Floor<E>` fails only with `Config` or `Provider`, on i686
(`TlsClientFloor.started_err`, for the i686 extractions). -/
add_decl_doc TlsClientFloor.I686.started_err

/-- `Client::with_tls12` over `Floor<E>` fails only with `Config` or `Provider`, on i686
(`TlsClientFloor.begun_err`, for the i686 extractions). -/
add_decl_doc TlsClientFloor.I686.begun_err

/-- `Client::with_tls12` over `Floor<E>` gives a client on a configuration that meets none of
`ConfigWhy`'s conditions, on i686 (`TlsClientFloor.begun_ok`, for the i686 extractions). -/
add_decl_doc TlsClientFloor.I686.begun_ok

/-- **The shipped link client authenticates its server, on i686** (`TlsClientFloor.shipped_link`,
for the i686 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.I686.shipped_link

/-- **The shipped dual client's first flight, on i686** (`TlsClientFloor.shipped_dual_sent`, for the
i686 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.I686.shipped_dual_sent
