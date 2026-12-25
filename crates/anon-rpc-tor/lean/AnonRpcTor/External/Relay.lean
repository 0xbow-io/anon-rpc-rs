/-
The external functions the relay group's functions reach, each defined as the Rust documentation
says or bound to the proved crate's own extraction:

- `u32::count_ones` is the number of one bits among the 32 of `self`.
- `Option::as_mut` lends the option's contents and takes back what the borrower leaves, as
  Aeneas models `Box::as_mut`.
- `onion::crypt::xor_into` stays the Aeneas template's `opaque` placeholder: Aeneas has no
  model of the `iter_mut().skip(..).zip(..)` loop in its body. A theorem that reaches it names
  its behavior as a premise (`Proofs.HsSha3.XorInto`), and the `onion_crypt` fuzz target
  checks the HS layer, `xor_into` included, against Arti's.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import Ct.Funs
public import AesGcm.Funs
public import KeccakKmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

/-- [core::num::{u32}::count_ones]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 84:8-84:44; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1292:4-1316:5
    Name pattern: [core::num::{u32}::count_ones]
    Visibility: public -/
@[rust_fun "core::num::{u32}::count_ones"]
def core.num.U32.count_ones (x : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 ((List.range 32).countP fun i => x.val.testBit i)⟩

/-- [core::option::{core::option::Option<T>}::as_mut]:
    Source: '/rustc/library/core/src/option.rs', lines 766:4-766:52
    Name pattern: [core::option::{core::option::Option<@T>}::as_mut]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_mut"]
def core.option.Option.as_mut
  {T : Type _} (o : Option T) : Result ((Option T) × (Option T → Option T)) :=
  ok (o, fun x => x)

/-- [anon_rpc_tor::onion::crypt::xor_into]:
    Source: 'crates/anon-rpc-tor/src/onion/crypt.rs', lines 98:0-115:1 -/
opaque onion.crypt.xor_into
  :
  Array Std.U64 25#usize → Std.Usize → Slice Std.U8 → Result (Array
    Std.U64 25#usize)

/-- The guard is `Unit` (EccP384's `ecc_field.dit.dit_state.Guard`), and setting it returns it,
as x25519's extraction defines it. -/
@[rust_fun "ecc_field::dit::dit_state::{ecc_field::dit::dit_state::Guard}::set"]
def ecc_field.dit.dit_state.Guard.set : Result ecc_field.dit.dit_state.Guard :=
  ok ()

/-- keccak-kmac's SHA3-256 rate and SHA-3 domain, values in its extraction and constants in this
one. -/
@[rust_const "keccak_kmac::fips202::SHA3_256_RATE"]
def keccak_kmac.fips202.SHA3_256_RATE := (ok _root_.keccak_kmac.fips202.SHA3_256_RATE : Result _)

@[rust_const "keccak_kmac::sponge::{keccak_kmac::sponge::Domain}::SHA3"]
def keccak_kmac.sponge.Domain.SHA3 := (ok _root_.keccak_kmac.sponge.Domain.SHA3 : Result _)

end anon_rpc_tor
