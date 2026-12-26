/-
The floor's headline theorems, carried over to the wasm32 extractions
(`TlsClientFloor.Wasm32.Transport`). Later theorems carry by adding their names to the list.
-/
import TlsClientFloor.Wasm32.Transport
import TlsClientFloor.Proofs.Shipped
import TlsClientFloor.Proofs.Public
import TlsClientFloor.Proofs.Dual12
import TlsClientFloor.Proofs.Link
import TlsClientFloor.Proofs.Sent
import AesGcm.Proofs.Wasm32Gcm
import Chacha20Poly1305.Proofs.Wasm32Aead
import EccP256.Proofs.Wasm32Carried
import EccP384.Proofs.Wasm32Carried
import X25519.Wasm32.Proofs.CarryOver
import Ed25519.Simd128.Proofs.Ed25519
import RsaVerify.Proofs.Wasm32Carried
import Sha2Hmac.Proofs.Simd128
import MlKemCrate.Proofs.Wasm32
import MlDsaVerify.Proofs.Wasm32
import X509Verify.Proofs.Wasm32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_floor_wasm32 TlsClientFloor.shipped TlsClientFloor.shipped_public
  TlsClientFloor.shipped_dual TlsClientFloor.started_err TlsClientFloor.begun_err
  TlsClientFloor.begun_ok TlsClientFloor.shipped_link
  TlsClientFloor.shipped_dual_sent

/-- **The shipped client authenticates its server, on wasm32** (`TlsClientFloor.shipped`, for the
wasm32 extractions with `simd128`). The one premise beyond the host's, `h32 :
System.Platform.numBits = 32`, is the target's word size: Lean leaves `usize` open, and
chacha20-poly1305's theorems for its 32-bit backend (`Chacha20Poly1305.Wasm32Aead`) take the size
wasm32 has. -/
add_decl_doc TlsClientFloor.Wasm32.shipped

/-- **The shipped client authenticates its server through `versions::Client`, on wasm32**
(`TlsClientFloor.shipped_public`, for the wasm32 extractions with `simd128`). The one premise beyond
the host's, `h32 : System.Platform.numBits = 32`, is the target's word size: Lean leaves `usize`
open, and chacha20-poly1305's theorems for its 32-bit backend (`Chacha20Poly1305.Wasm32Aead`) take
the size wasm32 has. -/
add_decl_doc TlsClientFloor.Wasm32.shipped_public

/-- **The shipped client with TLS 1.2 authenticates its server, on wasm32**
(`TlsClientFloor.shipped_dual`, for the wasm32 extractions with `simd128`). The one premise beyond
the host's, `h32 : System.Platform.numBits = 32`, is the target's word size, as for `shipped`. -/
add_decl_doc TlsClientFloor.Wasm32.shipped_dual

/-- `Client::new` over `Floor<E>` fails only with `Config` or `Provider`, on wasm32
(`TlsClientFloor.started_err`, for the wasm32 extractions with `simd128`, and the premise `h32`, as for `shipped`). -/
add_decl_doc TlsClientFloor.Wasm32.started_err

/-- `Client::with_tls12` over `Floor<E>` fails only with `Config` or `Provider`, on wasm32
(`TlsClientFloor.begun_err`, for the wasm32 extractions with `simd128`, and the premise `h32`, as for `shipped`). -/
add_decl_doc TlsClientFloor.Wasm32.begun_err

/-- `Client::with_tls12` over `Floor<E>` gives a client on a configuration that meets none of
`ConfigWhy`'s conditions, on wasm32 (`TlsClientFloor.begun_ok`, for the wasm32 extractions, with the premise `h32`, as for `shipped`). -/
add_decl_doc TlsClientFloor.Wasm32.begun_ok

/-- **The shipped link client authenticates its server, on wasm32** (`TlsClientFloor.shipped_link`,
for the wasm32 extractions, with the premise `h32`, as for `shipped`). -/
add_decl_doc TlsClientFloor.Wasm32.shipped_link

/-- **The shipped dual client's first flight, on wasm32** (`TlsClientFloor.shipped_dual_sent`, for the
wasm32 extractions, with the premise `h32`, as for `shipped`). -/
add_decl_doc TlsClientFloor.Wasm32.shipped_dual_sent
