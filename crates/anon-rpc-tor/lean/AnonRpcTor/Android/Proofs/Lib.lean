/-
aes-gcm's Android theorems in the form of the host's that take `cpuHasAes = true`. On
`aarch64-linux-android` `Ctr11::new`, `Ctr15::new` and `Aes128Dec::new` ask the CPU at run time and
key the Armv8 or the bitsliced engine, so aes-gcm proves them for every CPU (`AesGcm.CtrAndroid`,
`AesGcm.Cgo.Android`). The host's premise stands here over `cpuHasAes`, which is `true`, so the
theorems carried from the host take no premise about the CPU.
-/
import AnonRpcTor.Android.Transport
import AesGcm.Proofs.CgoAndroid

open Aeneas Aeneas.Std Result
open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.AesKey

namespace AnonRpcTor.Android.Lib

/-- What the host's premise `cpuHasAes = true` asks of the CPU on Android: nothing. -/
def cpuHasAes : Bool := true

theorem CtrHost.new128_spec (_ : cpuHasAes = true) (key iv : Std.Array Std.U8 16#usize) :
    aes_gcm.android.ctr.Ctr11.new key iv ⦃ c => AesGcm.CtrAndroid.CtrState c
      (aesCiph Aes.aes128 (AesGcm.CtrHost.key128 key)) (blk iv) 0 ⦄ :=
  AesGcm.CtrAndroid.new128_spec key iv

theorem CtrHost.new256_spec (_ : cpuHasAes = true) (key : Std.Array Std.U8 32#usize)
    (iv : Std.Array Std.U8 16#usize) :
    aes_gcm.android.ctr.Ctr15.new key iv ⦃ c => AesGcm.CtrAndroid.CtrState c
      (aesCiph Aes.aes256 (AesGcm.CtrHost.key256 key)) (blk iv) 0 ⦄ :=
  AesGcm.CtrAndroid.new256_spec key iv

theorem Cgo.Host.dec_new_spec (_ : cpuHasAes = true) (key : Std.Array Std.U8 16#usize) :
    aes_gcm.android.block.Aes128Dec.new key ⦃ d => AesGcm.Cgo.Android.DecKeyed d (blk key) ⦄ :=
  AesGcm.Cgo.Android.dec_new_spec key

end AnonRpcTor.Android.Lib
