/-
The floor's headline theorems, carried over to the x86_64 extractions
(`TlsClientFloor.X86.Transport`). Later theorems carry by adding their names to the list.
-/
import TlsClientFloor.X86.Transport
import TlsClientFloor.Proofs.Shipped
import TlsClientFloor.Proofs.Public
import TlsClientFloor.Proofs.Dual12
import TlsClientFloor.Proofs.Link
import TlsClientFloor.Proofs.Sent
import AesGcm.Proofs.X86Gcm
import Chacha20Poly1305.Proofs.X86Aead
import EccP256.Proofs.X86Carried
import EccP384.Proofs.X86Carried
import X25519.X86.Proofs.CarryOver
import Ed25519.X86.Proofs.CarryOver
import RsaVerify.Proofs.X86
import Sha2Hmac.Proofs.X86
import MlKemCrate.Proofs.X86
import MlDsaVerify.Proofs.X86
import X509Verify.Proofs.X86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_floor_x86 TlsClientFloor.shipped TlsClientFloor.shipped_public
  TlsClientFloor.shipped_dual TlsClientFloor.started_err TlsClientFloor.begun_err
  TlsClientFloor.begun_ok TlsClientFloor.shipped_link
  TlsClientFloor.shipped_dual_sent

/-- **The shipped client authenticates its server, on x86_64** (`TlsClientFloor.shipped`, for the
x86_64 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.X86.shipped

/-- **The shipped client authenticates its server through `versions::Client`, on x86_64**
(`TlsClientFloor.shipped_public`, for the x86_64 extractions), with the host's premises and no
others. -/
add_decl_doc TlsClientFloor.X86.shipped_public

/-- **The shipped client with TLS 1.2 authenticates its server, on x86_64**
(`TlsClientFloor.shipped_dual`, for the x86_64 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.X86.shipped_dual

/-- `Client::new` over `Floor<E>` fails only with `Config` or `Provider`, on x86_64
(`TlsClientFloor.started_err`, for the x86_64 extractions). -/
add_decl_doc TlsClientFloor.X86.started_err

/-- `Client::with_tls12` over `Floor<E>` fails only with `Config` or `Provider`, on x86_64
(`TlsClientFloor.begun_err`, for the x86_64 extractions). -/
add_decl_doc TlsClientFloor.X86.begun_err

/-- `Client::with_tls12` over `Floor<E>` gives a client on a configuration that meets none of
`ConfigWhy`'s conditions, on x86_64 (`TlsClientFloor.begun_ok`, for the x86_64 extractions). -/
add_decl_doc TlsClientFloor.X86.begun_ok

/-- **The shipped link client authenticates its server, on x86_64** (`TlsClientFloor.shipped_link`,
for the x86_64 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.X86.shipped_link

/-- **The shipped dual client's first flight, on x86_64** (`TlsClientFloor.shipped_dual_sent`, for the
x86_64 extractions), with the host's premises and no others. -/
add_decl_doc TlsClientFloor.X86.shipped_dual_sent
