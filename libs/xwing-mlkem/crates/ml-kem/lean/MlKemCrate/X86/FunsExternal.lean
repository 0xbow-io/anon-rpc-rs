/-
The functions the x86 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- keccak-kmac's hashes and sponges are that crate's as x86_64 compiles it
  (`KeccakKmac.X86.Funs`).
- Every other name is a function with no `#[cfg]`, so it resolves, inside the namespace
  `ml_kem.x86`, to the host's definition (`MlKemCrate.FunsExternal`).
-/
module
public import Aeneas
public import MlKemCrate.X86.Types
public import MlKemCrate.FunsExternal
public import KeccakKmac.X86.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ml_kem.x86

@[reducible] def keccak_kmac.fips202.Sha3_512.finalize :=
  @_root_.keccak_kmac.x86.fips202.Sha3_512.finalize

@[reducible] def keccak_kmac.fips202.Sha3_512.new :=
  @_root_.keccak_kmac.x86.fips202.Sha3_512.new

@[reducible] def keccak_kmac.fips202.Sha3_512.update :=
  @_root_.keccak_kmac.x86.fips202.Sha3_512.update

@[reducible] def keccak_kmac.fips202.Shake128.finalize :=
  @_root_.keccak_kmac.x86.fips202.Shake128.finalize

@[reducible] def keccak_kmac.fips202.Shake128.new :=
  @_root_.keccak_kmac.x86.fips202.Shake128.new

@[reducible] def keccak_kmac.fips202.Shake128.update :=
  @_root_.keccak_kmac.x86.fips202.Shake128.update

@[reducible] def keccak_kmac.fips202.Shake256.finalize :=
  @_root_.keccak_kmac.x86.fips202.Shake256.finalize

@[reducible] def keccak_kmac.fips202.Shake256.new :=
  @_root_.keccak_kmac.x86.fips202.Shake256.new

@[reducible] def keccak_kmac.fips202.Shake256.update :=
  @_root_.keccak_kmac.x86.fips202.Shake256.update

@[reducible] def keccak_kmac.fips202.sha3_256 :=
  @_root_.keccak_kmac.x86.fips202.sha3_256

@[reducible] def keccak_kmac.sponge.Squeezing.squeeze :=
  @_root_.keccak_kmac.x86.sponge.Squeezing.squeeze

@[reducible] def keccak_kmac.sponge.Squeezing.squeeze_block :=
  @_root_.keccak_kmac.x86.sponge.Squeezing.squeeze_block

@[reducible] def keccak_kmac.x2.SpongeX2.absorb_final :=
  @_root_.keccak_kmac.x86.x2.SpongeX2.absorb_final

@[reducible] def keccak_kmac.x2.SpongeX2.squeeze_blocks :=
  @_root_.keccak_kmac.x86.x2.SpongeX2.squeeze_blocks

end ml_kem.x86
