/-
aes-gcm's x86_64 theorems in the form of the host's whose premises they drop. On x86_64
`Ctr11::new`, `Ctr15::new` and `Aes128Dec::new` ask the CPU at run time and key the AES-NI or the
bitsliced engine, and `Uhf::new` keys GHASH for every `N`, so aes-gcm proves them with no premise
(`AesGcm.CtrX86`, `AesGcm.Cgo.X86`). The host's premises stand here unused, `cpuHasAes = true` over
`cpuHasAes`, which is `true`, so the theorems carried from the host take no premise about the CPU.
-/
import AnonRpcTor.X86.Transport
import AesGcm.Proofs.CtrX86
import AesGcm.Proofs.CgoX86
import AesGcm.Proofs.CgoDecX86
import Sha1.Proofs.Targets
import Sha2Hmac.Proofs.X86
import KeccakKmac.Proofs.Targets
import RsaVerify.Proofs.X86
import X509Verify.Proofs.X86
import Ecc25519.X86.Proofs.CarryOver
import X25519.X86.Proofs.CarryOver
import Ed25519.X86.Proofs.CarryOver

open Aeneas Aeneas.Std Result
open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.AesKey

namespace AnonRpcTor.X86.Lib

/-- What the host's premise `cpuHasAes = true` asks of the CPU on x86_64: nothing. -/
def cpuHasAes : Bool := true

theorem CtrHost.new128_spec (_ : cpuHasAes = true) (key iv : Std.Array Std.U8 16#usize) :
    aes_gcm.x86.ctr.Ctr11.new key iv ⦃ c => AesGcm.CtrX86.CtrState c
      (aesCiph Aes.aes128 (AesGcm.CtrHost.key128 key)) (blk iv) 0 ⦄ :=
  AesGcm.CtrX86.new128_spec key iv

theorem CtrHost.new256_spec (_ : cpuHasAes = true) (key : Std.Array Std.U8 32#usize)
    (iv : Std.Array Std.U8 16#usize) :
    aes_gcm.x86.ctr.Ctr15.new key iv ⦃ c => AesGcm.CtrX86.CtrState c
      (aesCiph Aes.aes256 (AesGcm.CtrHost.key256 key)) (blk iv) 0 ⦄ :=
  AesGcm.CtrX86.new256_spec key iv

theorem Cgo.Host.dec_new_spec (_ : cpuHasAes = true) (key : Std.Array Std.U8 16#usize) :
    aes_gcm.x86.block.Aes128Dec.new key ⦃ d => AesGcm.Cgo.X86.DecKeyed d (blk key) ⦄ :=
  AesGcm.Cgo.X86.dec_new_spec key

theorem Cgo.Host.polyval_new_spec (N : Std.Usize) (_ : N.val = 2 ∨ N.val = 8)
    (h : Std.Array Std.U8 16#usize) :
    aes_gcm.x86.polyval.Uhf.new N h ⦃ u => AesGcm.Cgo.X86.PolyvalKeyed u (blk h) ⦄ :=
  AesGcm.Cgo.X86.polyval_new_spec N h

end AnonRpcTor.X86.Lib
