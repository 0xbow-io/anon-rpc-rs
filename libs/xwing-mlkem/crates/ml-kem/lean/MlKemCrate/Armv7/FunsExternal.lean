/-
The functions the armv7 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- keccak-kmac's hashes and sponges are that crate's as 32-bit ARM compiles it
  (`KeccakKmac.Armv7.Funs`).
- Every other name is a function with no `#[cfg]`, so it resolves, inside the namespace
  `ml_kem.armv7`, to the host's definition (`MlKemCrate.FunsExternal`).
-/
module
public import Aeneas
public import MlKemCrate.Armv7.Types
public import MlKemCrate.FunsExternal
public import KeccakKmac.Armv7.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ml_kem.armv7

@[reducible] def keccak_kmac.fips202.Sha3_512.finalize :=
  @_root_.keccak_kmac.armv7.fips202.Sha3_512.finalize

@[reducible] def keccak_kmac.fips202.Sha3_512.new :=
  @_root_.keccak_kmac.armv7.fips202.Sha3_512.new

@[reducible] def keccak_kmac.fips202.Sha3_512.update :=
  @_root_.keccak_kmac.armv7.fips202.Sha3_512.update

@[reducible] def keccak_kmac.fips202.Shake128.finalize :=
  @_root_.keccak_kmac.armv7.fips202.Shake128.finalize

@[reducible] def keccak_kmac.fips202.Shake128.new :=
  @_root_.keccak_kmac.armv7.fips202.Shake128.new

@[reducible] def keccak_kmac.fips202.Shake128.update :=
  @_root_.keccak_kmac.armv7.fips202.Shake128.update

@[reducible] def keccak_kmac.fips202.Shake256.finalize :=
  @_root_.keccak_kmac.armv7.fips202.Shake256.finalize

@[reducible] def keccak_kmac.fips202.Shake256.new :=
  @_root_.keccak_kmac.armv7.fips202.Shake256.new

@[reducible] def keccak_kmac.fips202.Shake256.update :=
  @_root_.keccak_kmac.armv7.fips202.Shake256.update

@[reducible] def keccak_kmac.fips202.sha3_256 :=
  @_root_.keccak_kmac.armv7.fips202.sha3_256

@[reducible] def keccak_kmac.sponge.Squeezing.squeeze :=
  @_root_.keccak_kmac.armv7.sponge.Squeezing.squeeze

@[reducible] def keccak_kmac.sponge.Squeezing.squeeze_block :=
  @_root_.keccak_kmac.armv7.sponge.Squeezing.squeeze_block

@[reducible] def keccak_kmac.x2.SpongeX2.absorb_final :=
  @_root_.keccak_kmac.armv7.x2.SpongeX2.absorb_final

@[reducible] def keccak_kmac.x2.SpongeX2.squeeze_blocks :=
  @_root_.keccak_kmac.armv7.x2.SpongeX2.squeeze_blocks

end ml_kem.armv7
