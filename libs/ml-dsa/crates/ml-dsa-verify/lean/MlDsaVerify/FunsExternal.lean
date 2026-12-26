/-
The functions the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- sha2-hmac's six hashes come from that crate's own extraction (`Sha2Hmac.Funs`), where
  `Sha2Hmac.C256.sha256_spec` and its siblings prove each equal to FIPS 180-4.
- keccak-kmac's SHAKE, SHA-3 and two- and four-lane sponges come from that crate's own
  extraction (`KeccakKmac.Funs`), where `keccak_kmac.Sponge.shake128_spec` and its siblings prove
  them equal to FIPS 202. Its three constants are wrapped below as the computations the
  extraction expects.
- `From<u8> for i32` widens. `i32::abs` fails on `i32::MIN`, which overflows, as the rest of the
  extraction treats an overflow. `TryFrom<usize> for u8` is Aeneas's unsigned conversion.
- `Hash for isize` writes the value's eight (or, on a 32-bit target, four) little-endian bytes,
  as `Hasher::write_isize` does on every target the crate builds for. Only `#[derive(Hash)]` on
  `ParameterSet` reaches it.
-/
module
public import Aeneas
public import MlDsaVerify.Types
public import Sha2Hmac.Funs
public import KeccakKmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ml_dsa_verify

/-! keccak-kmac's constants, which the extraction reads as computations because it sees only
their declarations. Inside `ml_dsa_verify` these names shadow keccak-kmac's for the generated
code. -/

def keccak_kmac.fips202.SHAKE128_RATE : Result Std.Usize :=
  ok _root_.keccak_kmac.fips202.SHAKE128_RATE

def keccak_kmac.fips202.SHAKE256_RATE : Result Std.Usize :=
  ok _root_.keccak_kmac.fips202.SHAKE256_RATE

def keccak_kmac.sponge.Domain.SHAKE : Result _root_.keccak_kmac.sponge.Domain :=
  ok _root_.keccak_kmac.sponge.Domain.SHAKE

end ml_dsa_verify

@[rust_fun "core::convert::num::{core::convert::From<i32, u8>}::from"]
def I32.Insts.CoreConvertFromU8.from (x : Std.U8) : Result Std.I32 := ok ⟨x.bv.setWidth 32⟩

@[rust_fun "core::num::{i32}::abs"]
def core.num.I32.abs (x : Std.I32) : Result Std.I32 :=
  if x.val = -2 ^ 31 then fail .integerOverflow
  else if x.val < 0 then ok ⟨-x.bv⟩ else ok x

def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 x

/-- The `n` little-endian bytes of `x`. -/
def leBytes {w : Nat} (x : BitVec w) (n : Nat) : List Std.U8 :=
  List.ofFn fun i : Fin n => (⟨(x >>> (8 * i.val)).setWidth 8⟩ : Std.U8)

def Isize.Insts.CoreHashHash.hash {H : Type _} (HasherInst : core.hash.Hasher H) (x : Std.Isize)
    (h : H) : Result H :=
  HasherInst.write h (Slice.from (leBytes x.bv (System.Platform.numBits / 8)) (by
    simp only [leBytes, List.length_ofFn]
    rcases System.Platform.numBits_eq with e | e <;> simp [e, Usize.max, Usize.numBits]))
