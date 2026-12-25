#!/usr/bin/env bash
# ml-dsa-verify's Lean development: the Charon and Aeneas extraction of the whole crate (the
# `kat` feature's test interface aside), every proof against the ML-DSA specification in
# libs/ml-dsa/lean, and the axiom list, through the workspace's check (lean/harness/check.sh
# names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=MlDsaVerify
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::arith crate::encode crate::ntt crate::params crate::prehash
  crate::rounding crate::sample crate::verify)
# The SHAKE, SHA-3 and four- and two-lane sponges of keccak-kmac and the SHA-2 hashes of
# sha2-hmac are other crates' functions. MlDsaVerify/TypesExternal.lean and FunsExternal.lean take
# them from those crates' own extractions (libs/keccak/lean/kmac and
# libs/sha2/crates/sha2-hmac/lean), where they are proved equal to FIPS 202 and FIPS 180-4.
# The four conversions and `i32::abs` are core's, which Aeneas's library leaves out.
readonly EXTERNAL_TYPES=(keccak_kmac.fips202.Shake128 keccak_kmac.fips202.Shake256
  keccak_kmac.sponge.Domain keccak_kmac.sponge.Squeezing keccak_kmac.x2.SpongeX2
  keccak_kmac.x4.SpongeX4)
readonly EXTERNAL_FUNS=(I32.Insts.CoreConvertFromU8.from Isize.Insts.CoreHashHash.hash
  U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.I32.abs
  keccak_kmac.fips202.SHAKE128_RATE keccak_kmac.fips202.SHAKE256_RATE
  keccak_kmac.fips202.Shake128.finalize keccak_kmac.fips202.Shake128.new
  keccak_kmac.fips202.Shake128.update keccak_kmac.fips202.Shake256.finalize
  keccak_kmac.fips202.Shake256.new keccak_kmac.fips202.Shake256.update
  keccak_kmac.fips202.sha3_224 keccak_kmac.fips202.sha3_256 keccak_kmac.fips202.sha3_384
  keccak_kmac.fips202.sha3_512 keccak_kmac.fips202.shake128 keccak_kmac.fips202.shake256
  keccak_kmac.sponge.Domain.SHAKE keccak_kmac.sponge.Squeezing.squeeze
  keccak_kmac.sponge.Squeezing.squeeze_block keccak_kmac.x2.SpongeX2.absorb_final
  keccak_kmac.x2.SpongeX2.squeeze_blocks keccak_kmac.x4.SpongeX4.absorb_final
  keccak_kmac.x4.SpongeX4.squeeze_blocks sha2_hmac.sha256.sha224 sha2_hmac.sha256.sha256
  sha2_hmac.sha512.sha384 sha2_hmac.sha512.sha512 sha2_hmac.sha512.sha512_224
  sha2_hmac.sha512.sha512_256)
readonly RELATIVE_SOURCES=true
# The wasm32 extraction, with `simd128` as the browser worker builds it: the same code, which has no
# `#[cfg]`, over keccak-kmac's and sha2-hmac's wasm32 builds. It shares every type with the host,
# and MlDsaVerify/Proofs/Wasm32.lean proves each function equal to the host's with sha2-hmac's
# `carry`.
readonly EXTRACTIONS=(Wasm32)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_NAMESPACE=ml_dsa_verify.wasm32
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_HOST_TYPES=(params.Gamma2 params.Params error.Refusal error.KeyError params.ParameterSet prehash.PreHash
  sample.SamplingBound sample.BallStream verify.VerifyingKey verify.context_len.closure)
readonly Wasm32_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Wasm32_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

lean_check "$@"
