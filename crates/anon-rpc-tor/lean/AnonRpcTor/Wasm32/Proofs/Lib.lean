/-
aes-gcm's wasm32 theorems in the form of the host's whose premises they drop. On wasm32
`Ctr11::new`, `Ctr15::new` and `Aes128Dec::new` key the bitsliced engine, the only one, and
`Uhf::new` keys GHASH for every `N`, so aes-gcm proves them with no premise (`AesGcm.CtrWasm32`,
`AesGcm.Cgo.Wasm32`). The host's premises stand here unused, `cpuHasAes = true` over `cpuHasAes`,
which is `true`, so the theorems carried from the host take no premise about the CPU.
-/
import AnonRpcTor.Wasm32.Transport
import AesGcm.Proofs.CtrWasm32
import AesGcm.Proofs.CgoWasm32
import AesGcm.Proofs.CgoDecWasm32
import Sha1.Proofs.Targets
import Sha2Hmac.Proofs.Simd128
import KeccakKmac.Proofs.Targets
import RsaVerify.Proofs.Wasm32Carried
import RsaVerify.Proofs.Wasm32Carry
import X509Verify.Proofs.Wasm32
import Ecc25519.Wasm32.Proofs.CarryOver
import X25519.Wasm32.Proofs.CarryOver
import Ed25519.Simd128.Proofs.Ed25519

open Aeneas Aeneas.Std Result
open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.AesKey

namespace AnonRpcTor.Wasm32.Lib

/-- What the host's premise `cpuHasAes = true` asks of the CPU on wasm32: nothing. -/
def cpuHasAes : Bool := true

theorem CtrHost.new128_spec (_ : cpuHasAes = true) (key iv : Std.Array Std.U8 16#usize) :
    aes_gcm.wasm32.ctr.Ctr11.new key iv ⦃ c => AesGcm.CtrWasm32.CtrState c
      (aesCiph Aes.aes128 (AesGcm.CtrHost.key128 key)) (blk iv) 0 ⦄ :=
  AesGcm.CtrWasm32.new128_spec key iv

theorem CtrHost.new256_spec (_ : cpuHasAes = true) (key : Std.Array Std.U8 32#usize)
    (iv : Std.Array Std.U8 16#usize) :
    aes_gcm.wasm32.ctr.Ctr15.new key iv ⦃ c => AesGcm.CtrWasm32.CtrState c
      (aesCiph Aes.aes256 (AesGcm.CtrHost.key256 key)) (blk iv) 0 ⦄ :=
  AesGcm.CtrWasm32.new256_spec key iv

theorem Cgo.Host.dec_new_spec (_ : cpuHasAes = true) (key : Std.Array Std.U8 16#usize) :
    aes_gcm.wasm32.block.Aes128Dec.new key ⦃ d => AesGcm.Cgo.Wasm32.DecKeyed d (blk key) ⦄ :=
  AesGcm.Cgo.Wasm32.dec_new_spec key

theorem Cgo.Host.polyval_new_spec (N : Std.Usize) (_ : N.val = 2 ∨ N.val = 8)
    (h : Std.Array Std.U8 16#usize) :
    aes_gcm.wasm32.polyval.Uhf.new N h ⦃ u => AesGcm.Cgo.Wasm32.PolyvalKeyed u (blk h) ⦄ :=
  AesGcm.Cgo.Wasm32.polyval_new_spec N h

end AnonRpcTor.Wasm32.Lib
