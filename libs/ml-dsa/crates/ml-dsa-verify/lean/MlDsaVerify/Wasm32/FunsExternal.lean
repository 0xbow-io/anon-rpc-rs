/-
The functions the wasm32 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- keccak-kmac's hashes and sponges are that crate's as wasm32 with `simd128` compiles it
  (`KeccakKmac.Wasm32.Funs`), and sha2-hmac's hashes are its `simd128` build's
  (`Sha2Hmac.Simd128.Funs`).
- Every other name has no `#[cfg]`, so it resolves, inside the namespace `ml_dsa_verify.wasm32`, to
  the host's definition (`MlDsaVerify.FunsExternal`).
-/
module
public import Aeneas
public import MlDsaVerify.Wasm32.Types
public import MlDsaVerify.FunsExternal
public import KeccakKmac.Wasm32.Funs
public import Sha2Hmac.Simd128.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ml_dsa_verify.wasm32

@[reducible] def keccak_kmac.fips202.Shake128.finalize :=
  @_root_.keccak_kmac.wasm32.fips202.Shake128.finalize

@[reducible] def keccak_kmac.fips202.Shake128.new :=
  @_root_.keccak_kmac.wasm32.fips202.Shake128.new

@[reducible] def keccak_kmac.fips202.Shake128.update :=
  @_root_.keccak_kmac.wasm32.fips202.Shake128.update

@[reducible] def keccak_kmac.fips202.Shake256.finalize :=
  @_root_.keccak_kmac.wasm32.fips202.Shake256.finalize

@[reducible] def keccak_kmac.fips202.Shake256.new :=
  @_root_.keccak_kmac.wasm32.fips202.Shake256.new

@[reducible] def keccak_kmac.fips202.Shake256.update :=
  @_root_.keccak_kmac.wasm32.fips202.Shake256.update

@[reducible] def keccak_kmac.fips202.sha3_224 :=
  @_root_.keccak_kmac.wasm32.fips202.sha3_224

@[reducible] def keccak_kmac.fips202.sha3_256 :=
  @_root_.keccak_kmac.wasm32.fips202.sha3_256

@[reducible] def keccak_kmac.fips202.sha3_384 :=
  @_root_.keccak_kmac.wasm32.fips202.sha3_384

@[reducible] def keccak_kmac.fips202.sha3_512 :=
  @_root_.keccak_kmac.wasm32.fips202.sha3_512

@[reducible] def keccak_kmac.fips202.shake128 :=
  @_root_.keccak_kmac.wasm32.fips202.shake128

@[reducible] def keccak_kmac.fips202.shake256 :=
  @_root_.keccak_kmac.wasm32.fips202.shake256

@[reducible] def keccak_kmac.sponge.Squeezing.squeeze :=
  @_root_.keccak_kmac.wasm32.sponge.Squeezing.squeeze

@[reducible] def keccak_kmac.sponge.Squeezing.squeeze_block :=
  @_root_.keccak_kmac.wasm32.sponge.Squeezing.squeeze_block

@[reducible] def keccak_kmac.x2.SpongeX2.absorb_final :=
  @_root_.keccak_kmac.wasm32.x2.SpongeX2.absorb_final

@[reducible] def keccak_kmac.x2.SpongeX2.squeeze_blocks :=
  @_root_.keccak_kmac.wasm32.x2.SpongeX2.squeeze_blocks

@[reducible] def keccak_kmac.x4.SpongeX4.absorb_final :=
  @_root_.keccak_kmac.wasm32.x4.SpongeX4.absorb_final

@[reducible] def keccak_kmac.x4.SpongeX4.squeeze_blocks :=
  @_root_.keccak_kmac.wasm32.x4.SpongeX4.squeeze_blocks

@[reducible] def sha2_hmac.sha256.sha224 :=
  @_root_.sha2_hmac.simd128.sha256.sha224

@[reducible] def sha2_hmac.sha256.sha256 :=
  @_root_.sha2_hmac.simd128.sha256.sha256

@[reducible] def sha2_hmac.sha512.sha384 :=
  @_root_.sha2_hmac.simd128.sha512.sha384

@[reducible] def sha2_hmac.sha512.sha512 :=
  @_root_.sha2_hmac.simd128.sha512.sha512

@[reducible] def sha2_hmac.sha512.sha512_224 :=
  @_root_.sha2_hmac.simd128.sha512.sha512_224

@[reducible] def sha2_hmac.sha512.sha512_256 :=
  @_root_.sha2_hmac.simd128.sha512.sha512_256

end ml_dsa_verify.wasm32
