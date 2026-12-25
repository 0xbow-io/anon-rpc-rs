/-
The external functions the auth group's functions reach. Each is defined from the Rust
documentation of the standard-library function it names, or bound to the proved crate's own
extraction: HMAC is sha2-hmac's, `macs_equal` is ct-choice's `ct_eq`, and `SEQUENCE` is x509-verify's.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import Ct.Funs
public import KeccakKmac.Funs
public import Sha2Hmac.Funs
public import X25519.Funs
public import X509Verify.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

/-- [core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<usize, core::num::error::TryFromIntError> for u64}::try_from]:
    Source: '/rustc/library/core/src/convert/num.rs', lines 341:12-341:68; this code is generated from a macro invocation at: '/rustc/library/core/src/convert/num.rs', lines 562:4-562:48
    Name pattern: [core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u64, usize, core::num::error::TryFromIntError>}::try_from]
    Visibility: public -/
@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u64, usize, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 i

/-- [core::num::{u64}::saturating_mul]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 2614:8-2614:60; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1324:4-1348:5
    Name pattern: [core::num::{u64}::saturating_mul]
    Visibility: public -/
@[rust_fun "core::num::{u64}::saturating_mul"]
def core.num.U64.saturating_mul (x y : Std.U64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat _ (Min.min U64.max (x.val * y.val))⟩

/-- [core::option::{core::option::Option<T>}::filter]:
    Source: '/rustc/library/core/src/option.rs', lines 1576:4-1579:28
    Name pattern: [core::option::{core::option::Option<@T>}::filter]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::filter"]
def core.option.Option.filter {T : Type _} {P : Type _}
    (opsfunctionFnOncePTupleSharedTBoolInst : core.ops.function.FnOnce P T Bool)
    (o : Option T) (predicate : P) : Result (Option T) :=
  match o with
  | some v => do
    let keep ← opsfunctionFnOncePTupleSharedTBoolInst.call_once predicate v
    ok (if keep then some v else none)
  | none => ok none

/-- [core::option::{core::option::Option<T>}::is_none_or]:
    Source: '/rustc/library/core/src/option.rs', lines 708:4-708:95
    Name pattern: [core::option::{core::option::Option<@T>}::is_none_or]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::is_none_or"]
def core.option.Option.is_none_or {T : Type _} {T1 : Type _}
    (opsfunctionFnOnceT1TupleTBoolInst : core.ops.function.FnOnce T1 T Bool)
    (o : Option T) (f : T1) : Result Bool :=
  match o with
  | some v => opsfunctionFnOnceT1TupleTBoolInst.call_once f v
  | none => ok true

/-- [core::option::{core::option::Option<T>}::or]:
    Source: '/rustc/library/core/src/option.rs', lines 1619:4-1621:28
    Name pattern: [core::option::{core::option::Option<@T>}::or]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::or"]
def core.option.Option.or {T : Type _} (a b : Option T) : Result (Option T) :=
  match a with
  | some v => ok (some v)
  | none => ok b

/-- [core::option::{core::option::Option<T>}::unwrap_or_default]:
    Source: '/rustc/library/core/src/option.rs', lines 1093:4-1095:27
    Name pattern: [core::option::{core::option::Option<@T>}::unwrap_or_default]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default {T : Type _}
    (defaultDefaultInst : core.default.Default T) (o : Option T) : Result T :=
  match o with
  | some v => ok v
  | none => defaultDefaultInst.default

/-- [core::result::{core::result::Result<T, E>}::is_err]:
    Source: '/rustc/library/core/src/result.rs', lines 647:4-647:38
    Name pattern: [core::result::{core::result::Result<@T, @E>}::is_err]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_err"]
def core.result.Result.is_err {T : Type _} {E : Type _} (r : core.result.Result T E) :
    Result Bool :=
  match r with
  | .Ok _ => ok false
  | .Err _ => ok true

/-- [core::slice::{[T]}::first_mut]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 180:4-180:55
    Name pattern: [core::slice::{[@T]}::first_mut]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::first_mut"]
def core.slice.Slice.first_mut {T : Type _} (s : Slice T) :
    Result ((Option T) × (Option T → Slice T)) :=
  ok (s.val.head?, fun o =>
    match o with
    | some x => Slice.setAtNat s 0 x
    | none => s)

/-- ct-choice's `CtEq` implementation for `u8`, as its trait record: `ct_difference` is the
crate's own, and `ct_eq` and `ct_ne` are the trait's default methods. -/
def u8CtEq : _root_.ct_choice.traits.CtEq Std.U8 where
  ct_difference := _root_.ct_choice.U8.Insts.Ct_choiceTraitsCtEq.ct_difference
  ct_eq := fun a b => do
    let d ← _root_.ct_choice.U8.Insts.Ct_choiceTraitsCtEq.ct_difference a b
    _root_.ct_choice.choice.Choice.from_zero d
  ct_ne := fun a b => do
    let d ← _root_.ct_choice.U8.Insts.Ct_choiceTraitsCtEq.ct_difference a b
    _root_.ct_choice.choice.Choice.from_nonzero d

/-- [anon_rpc_tor::handshake::macs_equal]:
    Source: 'crates/anon-rpc-tor/src/handshake.rs', lines 252:0-254:1 -/
def handshake.macs_equal (a b : Array Std.U8 32#usize) : Result ct_choice.choice.Choice := do
  let d ← _root_.ct_choice.Array.Insts.Ct_choiceTraitsCtEq.ct_difference u8CtEq a b
  _root_.ct_choice.choice.Choice.from_zero d

/-- x509-verify's SEQUENCE tag, a value in its extraction and a constant in this one. -/
@[rust_const "x509_verify::der::SEQUENCE"]
def x509_verify.der.SEQUENCE : Result x509_verify.der.Tag := ok _root_.x509_verify.der.SEQUENCE

/-- Tor's extraction of sha2-hmac's `Sealed` trait drops `keys_in_pairs` and `first_block_pair`,
which tor never calls. The SHA-2 instances take both from the trait's defaults, so `toLib` fills
them with those defaults and gives the library's record. -/
def sha2_hmac.hash.sealed.Sealed.toLib {H : Type _} {S : Type _}
    (s : sha2_hmac.hash.sealed.Sealed H S) : _root_.sha2_hmac.hash.sealed.Sealed H S where
  coremarkerCopyInst := s.coremarkerCopyInst
  first_block := s.first_block
  after_first_block := s.after_first_block
  finish_second_block := s.finish_second_block
  wipe_state := s.wipe_state
  keys_in_pairs := _root_.sha2_hmac.hash.sealed.Sealed.keys_in_pairs.default H S
  first_block_pair := fun a b => do
    let t ← s.first_block a
    let t1 ← s.first_block b
    ok (t, t1)
  counter_pairs_available := s.counter_pairs_available
  finish_tail := s.finish_tail
  xor_counter_pairs := s.xor_counter_pairs

/-- Tor's `HashFunction` record as the library's, through `Sealed.toLib`. -/
def sha2_hmac.hash.HashFunction.toLib {H : Type _} {D : Type _} {S : Type _}
    (i : sha2_hmac.hash.HashFunction H D S) : _root_.sha2_hmac.hash.HashFunction H D S where
  BLOCK_LEN := i.BLOCK_LEN
  OUTPUT_LEN := i.OUTPUT_LEN
  corecloneCloneInst := i.corecloneCloneInst
  sealedSealedInst := i.sealedSealedInst.toLib
  coremarkerCopyInst := i.coremarkerCopyInst
  coreconvertAsRefSelf_DigestSliceU8Inst := i.coreconvertAsRefSelf_DigestSliceU8Inst
  coreconvertAsMutSelf_DigestSliceU8Inst := i.coreconvertAsMutSelf_DigestSliceU8Inst
  corefmtDebugInst := i.corefmtDebugInst
  corecmpPartialEqInst := i.corecmpPartialEqInst
  corecmpEqInst := i.corecmpEqInst
  new := i.new
  update := i.update
  finalize := i.finalize
  zero_digest := i.zero_digest
  update_unwiped := i.update_unwiped
  finalize_unwiped := i.finalize_unwiped

/-- [sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<H, Clause0_Digest, Clause0_Clause1_State>}::finalize]:
    sha2-hmac's own `finalize` on the library's record of the instance. -/
@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::finalize"]
def sha2_hmac.hmac.Hmac.finalize
  {H : Type _} {Clause0_Digest : Type _} {Clause0_Clause1_State : Type _}
  (hashHashFunctionInst : sha2_hmac.hash.HashFunction H Clause0_Digest
  Clause0_Clause1_State)
  (mac : _root_.sha2_hmac.hmac.Hmac H Clause0_Digest Clause0_Clause1_State) :
  Result Clause0_Digest :=
  _root_.sha2_hmac.hmac.Hmac.finalize hashHashFunctionInst.toLib mac

/-- [sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<H, Clause0_Digest, Clause0_Clause1_State>}::new]:
    sha2-hmac's own `new` on the library's record of the instance. -/
@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::new"]
def sha2_hmac.hmac.Hmac.new
  {H : Type _} {Clause0_Digest : Type _} {Clause0_Clause1_State : Type _}
  (hashHashFunctionInst : sha2_hmac.hash.HashFunction H Clause0_Digest
  Clause0_Clause1_State) (key : Slice Std.U8) :
  Result (_root_.sha2_hmac.hmac.Hmac H Clause0_Digest Clause0_Clause1_State) :=
  _root_.sha2_hmac.hmac.Hmac.new hashHashFunctionInst.toLib key

/-- [sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<H, Clause0_Digest, Clause0_Clause1_State>}::update]:
    sha2-hmac's own `update` on the library's record of the instance. -/
@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::update"]
def sha2_hmac.hmac.Hmac.update
  {H : Type _} {Clause0_Digest : Type _} {Clause0_Clause1_State : Type _}
  (hashHashFunctionInst : sha2_hmac.hash.HashFunction H Clause0_Digest
  Clause0_Clause1_State)
  (mac : _root_.sha2_hmac.hmac.Hmac H Clause0_Digest Clause0_Clause1_State) (data : Slice Std.U8) :
  Result (_root_.sha2_hmac.hmac.Hmac H Clause0_Digest Clause0_Clause1_State) :=
  _root_.sha2_hmac.hmac.Hmac.update hashHashFunctionInst.toLib mac data

end anon_rpc_tor
