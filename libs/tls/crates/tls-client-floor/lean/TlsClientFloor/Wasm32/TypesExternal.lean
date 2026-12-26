/-
The types the wasm32 extraction leaves external: the host's (`TlsClientFloor.TypesExternal`), but
for the AEADs' keys, which are aes-gcm's and chacha20-poly1305's wasm32 extractions'.
-/
module
public import TlsClientFloor.Types
public import AesGcm.Wasm32.Types
public import Chacha20Poly1305.Wasm32.Types
@[expose] public section

namespace tls_client_floor.wasm32

@[reducible] def aes_gcm.gcm.Aes128Gcm := _root_.aes_gcm.wasm32.gcm.Aes128Gcm
@[reducible] def aes_gcm.gcm.Aes256Gcm := _root_.aes_gcm.wasm32.gcm.Aes256Gcm
@[reducible] def chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305 :=
  _root_.chacha20_poly1305.wasm32.chacha20poly1305.ChaCha20Poly1305

end tls_client_floor.wasm32
