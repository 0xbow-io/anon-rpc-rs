/-
The types the x86_64 extraction leaves external: the host's (`TlsClientFloor.TypesExternal`), but
for the AEADs' keys, which are aes-gcm's and chacha20-poly1305's x86_64 extractions'.
-/
module
public import TlsClientFloor.Types
public import AesGcm.X86.Types
public import Chacha20Poly1305.X86.Types
@[expose] public section

namespace tls_client_floor.x86

@[reducible] def aes_gcm.gcm.Aes128Gcm := _root_.aes_gcm.x86.gcm.Aes128Gcm
@[reducible] def aes_gcm.gcm.Aes256Gcm := _root_.aes_gcm.x86.gcm.Aes256Gcm
@[reducible] def chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305 :=
  _root_.chacha20_poly1305.x86.chacha20poly1305.ChaCha20Poly1305

end tls_client_floor.x86
