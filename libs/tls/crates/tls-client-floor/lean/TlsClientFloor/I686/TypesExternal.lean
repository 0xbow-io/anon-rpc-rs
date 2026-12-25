/-
The types the i686 extraction leaves external: the host's (`TlsClientFloor.TypesExternal`), but
for the AEADs' keys, which are aes-gcm's and chacha20-poly1305's i686 extractions'.
-/
module
public import TlsClientFloor.Types
public import AesGcm.I686.Types
public import Chacha20Poly1305.I686.Types
@[expose] public section

namespace tls_client_floor.i686

@[reducible] def aes_gcm.gcm.Aes128Gcm := _root_.aes_gcm.i686.gcm.Aes128Gcm
@[reducible] def aes_gcm.gcm.Aes256Gcm := _root_.aes_gcm.i686.gcm.Aes256Gcm
@[reducible] def chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305 :=
  _root_.chacha20_poly1305.i686.chacha20poly1305.ChaCha20Poly1305

end tls_client_floor.i686
