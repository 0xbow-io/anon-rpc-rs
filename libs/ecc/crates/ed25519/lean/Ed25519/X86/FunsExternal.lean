/-
The functions the x86_64 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- SHA-512 is sha2-hmac's as x86_64 compiles it (`Sha2Hmac.X86.Funs`).
- ecc-field's `dit::no_dit::Guard::set` does nothing on a target without DIT.
- Every other name is a function that x86_64 compiles as the host does, so it resolves, inside the
  namespace `ed25519.x86`, to the host's definition (`Ed25519.FunsExternal`).
-/
module
public import Aeneas
public import Ed25519.X86.Types
public import Ed25519.FunsExternal
public import Sha2Hmac.X86.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ed25519.x86

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::new"]
def sha2_hmac.sha512.Sha512.new : Result _root_.sha2_hmac.sha512.Sha512 :=
  _root_.sha2_hmac.x86.sha512.Sha512.new

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::update"]
def sha2_hmac.sha512.Sha512.update (hasher : _root_.sha2_hmac.sha512.Sha512)
    (data : Slice Std.U8) : Result _root_.sha2_hmac.sha512.Sha512 :=
  _root_.sha2_hmac.x86.sha512.Sha512.update hasher data

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::finalize"]
def sha2_hmac.sha512.Sha512.finalize (hasher : _root_.sha2_hmac.sha512.Sha512) :
    Result (Array Std.U8 64#usize) :=
  _root_.sha2_hmac.x86.sha512.Sha512.finalize hasher

@[rust_fun "ecc_field::dit::no_dit::{ecc_field::dit::no_dit::Guard}::set"]
def ecc_field.dit.no_dit.Guard.set : Result ecc_field.dit.no_dit.Guard :=
  ok ()

end ed25519.x86
