/-
aes-gcm's armv7 theorems in the form of the host's whose premises they drop. On armv7 `Ctr11::new`,
`Ctr15::new` and `Aes128Dec::new` key the bitsliced engine, the only one, and `Uhf::new` keys GHASH
for every `N`, so aes-gcm proves them with no premise (`AesGcm.CtrArmv7`, `AesGcm.Cgo.Armv7`). The
host's premises stand here unused, `cpuHasAes = true` over `cpuHasAes`, which is `true`, so the
theorems carried from the host take no premise about the CPU.
-/
import AnonRpcTor.Armv7.Transport
import AesGcm.Proofs.CtrArmv7
import AesGcm.Proofs.CgoArmv7
import AesGcm.Proofs.CgoDecArmv7
import Sha1.Proofs.Targets
import Sha2Hmac.Proofs.Armv7
import KeccakKmac.Proofs.Targets
import RsaVerify.Proofs.Armv7Carried
import RsaVerify.Proofs.Armv7Carry
import X509Verify.Proofs.Armv7
import Ecc25519.Armv7.Proofs.CarryOver
import X25519.Armv7.Proofs.CarryOver
import Ed25519.Armv7.Proofs.CarryOver

open Aeneas Aeneas.Std Result
open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.AesKey

namespace AnonRpcTor.Armv7.Lib

/-- What the host's premise `cpuHasAes = true` asks of the CPU on armv7: nothing. -/
def cpuHasAes : Bool := true

theorem CtrHost.new128_spec (_ : cpuHasAes = true) (key iv : Std.Array Std.U8 16#usize) :
    aes_gcm.armv7.ctr.Ctr11.new key iv ⦃ c => AesGcm.CtrArmv7.CtrState c
      (aesCiph Aes.aes128 (AesGcm.CtrHost.key128 key)) (blk iv) 0 ⦄ :=
  AesGcm.CtrArmv7.new128_spec key iv

theorem CtrHost.new256_spec (_ : cpuHasAes = true) (key : Std.Array Std.U8 32#usize)
    (iv : Std.Array Std.U8 16#usize) :
    aes_gcm.armv7.ctr.Ctr15.new key iv ⦃ c => AesGcm.CtrArmv7.CtrState c
      (aesCiph Aes.aes256 (AesGcm.CtrHost.key256 key)) (blk iv) 0 ⦄ :=
  AesGcm.CtrArmv7.new256_spec key iv

theorem Cgo.Host.dec_new_spec (_ : cpuHasAes = true) (key : Std.Array Std.U8 16#usize) :
    aes_gcm.armv7.block.Aes128Dec.new key ⦃ d => AesGcm.Cgo.Armv7.DecKeyed d (blk key) ⦄ :=
  AesGcm.Cgo.Armv7.dec_new_spec key

theorem Cgo.Host.polyval_new_spec (N : Std.Usize) (_ : N.val = 2 ∨ N.val = 8)
    (h : Std.Array Std.U8 16#usize) :
    aes_gcm.armv7.polyval.Uhf.new N h ⦃ u => AesGcm.Cgo.Armv7.PolyvalKeyed u (blk h) ⦄ :=
  AesGcm.Cgo.Armv7.polyval_new_spec N h

end AnonRpcTor.Armv7.Lib
