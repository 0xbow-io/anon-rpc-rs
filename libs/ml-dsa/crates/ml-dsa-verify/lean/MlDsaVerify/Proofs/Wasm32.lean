/-
ml-dsa-verify on wasm32 with `simd128`. The crate has no `#[cfg]`, and the extraction binds
keccak-kmac's sponges and sha2-hmac's hashes to those crates' wasm32 builds
(`MlDsaVerify.Wasm32.FunsExternal`), which their packages prove equal to the host's. So sha2-hmac's
`carry` proves every function equal to the host's, and the host's theorems hold here.
-/
import MlDsaVerify.Wasm32.Funs
import MlDsaVerify.Proofs.Decode
import MlDsaVerify.Proofs.Correct
import MlDsaVerify.Proofs.Verify
import KeccakKmac.Proofs.Targets
import Sha2Hmac.Proofs.Simd128

open Aeneas Aeneas.Std Result

namespace ml_dsa_verify.wasm32

theorem keccak_kmac.fips202.Shake128.finalize.host_eq :
    @keccak_kmac.fips202.Shake128.finalize = @_root_.keccak_kmac.fips202.Shake128.finalize :=
  _root_.keccak_kmac.wasm32.fips202.Shake128.finalize.host_eq

theorem keccak_kmac.fips202.Shake128.new.host_eq :
    @keccak_kmac.fips202.Shake128.new = @_root_.keccak_kmac.fips202.Shake128.new :=
  _root_.keccak_kmac.wasm32.fips202.Shake128.new.host_eq

theorem keccak_kmac.fips202.Shake128.update.host_eq :
    @keccak_kmac.fips202.Shake128.update = @_root_.keccak_kmac.fips202.Shake128.update :=
  _root_.keccak_kmac.wasm32.fips202.Shake128.update.host_eq

theorem keccak_kmac.fips202.Shake256.finalize.host_eq :
    @keccak_kmac.fips202.Shake256.finalize = @_root_.keccak_kmac.fips202.Shake256.finalize :=
  _root_.keccak_kmac.wasm32.fips202.Shake256.finalize.host_eq

theorem keccak_kmac.fips202.Shake256.new.host_eq :
    @keccak_kmac.fips202.Shake256.new = @_root_.keccak_kmac.fips202.Shake256.new :=
  _root_.keccak_kmac.wasm32.fips202.Shake256.new.host_eq

theorem keccak_kmac.fips202.Shake256.update.host_eq :
    @keccak_kmac.fips202.Shake256.update = @_root_.keccak_kmac.fips202.Shake256.update :=
  _root_.keccak_kmac.wasm32.fips202.Shake256.update.host_eq

theorem keccak_kmac.fips202.sha3_224.host_eq :
    @keccak_kmac.fips202.sha3_224 = @_root_.keccak_kmac.fips202.sha3_224 :=
  _root_.keccak_kmac.wasm32.fips202.sha3_224.host_eq

theorem keccak_kmac.fips202.sha3_256.host_eq :
    @keccak_kmac.fips202.sha3_256 = @_root_.keccak_kmac.fips202.sha3_256 :=
  _root_.keccak_kmac.wasm32.fips202.sha3_256.host_eq

theorem keccak_kmac.fips202.sha3_384.host_eq :
    @keccak_kmac.fips202.sha3_384 = @_root_.keccak_kmac.fips202.sha3_384 :=
  _root_.keccak_kmac.wasm32.fips202.sha3_384.host_eq

theorem keccak_kmac.fips202.sha3_512.host_eq :
    @keccak_kmac.fips202.sha3_512 = @_root_.keccak_kmac.fips202.sha3_512 :=
  _root_.keccak_kmac.wasm32.fips202.sha3_512.host_eq

theorem keccak_kmac.fips202.shake128.host_eq :
    @keccak_kmac.fips202.shake128 = @_root_.keccak_kmac.fips202.shake128 :=
  _root_.keccak_kmac.wasm32.fips202.shake128.host_eq

theorem keccak_kmac.fips202.shake256.host_eq :
    @keccak_kmac.fips202.shake256 = @_root_.keccak_kmac.fips202.shake256 :=
  _root_.keccak_kmac.wasm32.fips202.shake256.host_eq

theorem keccak_kmac.sponge.Squeezing.squeeze.host_eq :
    @keccak_kmac.sponge.Squeezing.squeeze = @_root_.keccak_kmac.sponge.Squeezing.squeeze :=
  _root_.keccak_kmac.wasm32.sponge.Squeezing.squeeze.host_eq

theorem keccak_kmac.sponge.Squeezing.squeeze_block.host_eq :
    @keccak_kmac.sponge.Squeezing.squeeze_block = @_root_.keccak_kmac.sponge.Squeezing.squeeze_block :=
  _root_.keccak_kmac.wasm32.sponge.Squeezing.squeeze_block.host_eq

theorem keccak_kmac.x2.SpongeX2.absorb_final.host_eq :
    @keccak_kmac.x2.SpongeX2.absorb_final = @_root_.keccak_kmac.x2.SpongeX2.absorb_final :=
  _root_.keccak_kmac.wasm32.x2.SpongeX2.absorb_final.host_eq

theorem keccak_kmac.x2.SpongeX2.squeeze_blocks.host_eq :
    @keccak_kmac.x2.SpongeX2.squeeze_blocks = @_root_.keccak_kmac.x2.SpongeX2.squeeze_blocks :=
  _root_.keccak_kmac.wasm32.x2.SpongeX2.squeeze_blocks.host_eq

theorem keccak_kmac.x4.SpongeX4.absorb_final.host_eq :
    @keccak_kmac.x4.SpongeX4.absorb_final = @_root_.keccak_kmac.x4.SpongeX4.absorb_final :=
  _root_.keccak_kmac.wasm32.x4.SpongeX4.absorb_final.host_eq

theorem keccak_kmac.x4.SpongeX4.squeeze_blocks.host_eq :
    @keccak_kmac.x4.SpongeX4.squeeze_blocks = @_root_.keccak_kmac.x4.SpongeX4.squeeze_blocks :=
  _root_.keccak_kmac.wasm32.x4.SpongeX4.squeeze_blocks.host_eq

theorem sha2_hmac.sha256.sha224.host_eq :
    @sha2_hmac.sha256.sha224 = @_root_.sha2_hmac.sha256.sha224 :=
  _root_.sha2_hmac.simd128.sha256.sha224.host_eq

theorem sha2_hmac.sha256.sha256.host_eq :
    @sha2_hmac.sha256.sha256 = @_root_.sha2_hmac.sha256.sha256 :=
  _root_.sha2_hmac.simd128.sha256.sha256.host_eq

theorem sha2_hmac.sha512.sha384.host_eq :
    @sha2_hmac.sha512.sha384 = @_root_.sha2_hmac.sha512.sha384 :=
  _root_.sha2_hmac.simd128.sha512.sha384.host_eq

theorem sha2_hmac.sha512.sha512.host_eq :
    @sha2_hmac.sha512.sha512 = @_root_.sha2_hmac.sha512.sha512 :=
  _root_.sha2_hmac.simd128.sha512.sha512.host_eq

theorem sha2_hmac.sha512.sha512_224.host_eq :
    @sha2_hmac.sha512.sha512_224 = @_root_.sha2_hmac.sha512.sha512_224 :=
  _root_.sha2_hmac.simd128.sha512.sha512_224.host_eq

theorem sha2_hmac.sha512.sha512_256.host_eq :
    @sha2_hmac.sha512.sha512_256 = @_root_.sha2_hmac.sha512.sha512_256 :=
  _root_.sha2_hmac.simd128.sha512.sha512_256.host_eq

carry from ml_dsa_verify except

open MlDsaVerify
open MlDsa.Spec

theorem decode_spec (ps : params.ParameterSet) (encoded : Slice Std.U8) :
    verify.VerifyingKey.decode ps encoded ⦃ r =>
      if encoded.val.length = (psSpec ps).pkLen then
        ∃ key, r = .Ok key ∧ KeyOf (psSpec ps) (bytesOf encoded.val) key
      else r = .Err .Length ⦄ := by
  rw [verify.VerifyingKey.decode.host_eq]
  exact MlDsaVerify.decode_spec ps encoded

theorem verify_outcome (P : ParamSet) (pk : Bytes) (key : _root_.ml_dsa_verify.verify.VerifyingKey)
    (hK : KeyOf P pk key) (message context signature : Slice Std.U8) :
    verify.VerifyingKey.verify key message context signature ⦃ r =>
      if context.val.length > 255 then r = .Err .ContextTooLong
      else Outcome r (VerifyWith Bounds.profile P pk (bytesOf message.val) (bytesOf signature.val)
        (bytesOf context.val)) ⦄ := by
  rw [verify.VerifyingKey.verify.host_eq]
  exact MlDsaVerify.verify_outcome P pk key hK message context signature

/-- `accepts` decodes with the host's `decode`, which `decode.host_eq` proves equal to this one. -/
theorem verify_correct (ps : params.ParameterSet) (pk message context signature : Slice Std.U8) :
    accepts ps pk (fun key => verify.VerifyingKey.verify key message context signature) ⦃ b =>
      Agrees
        (VerifyWith Bounds.profile (psSpec ps) (bytesOf pk.val) (bytesOf message.val)
          (bytesOf signature.val) (bytesOf context.val))
        (Verify (psSpec ps) (bytesOf pk.val) (bytesOf message.val) (bytesOf signature.val)
          (bytesOf context.val)) b ⦄ := by
  rw [verify.VerifyingKey.verify.host_eq]
  exact MlDsaVerify.verify_correct ps pk message context signature

end ml_dsa_verify.wasm32
