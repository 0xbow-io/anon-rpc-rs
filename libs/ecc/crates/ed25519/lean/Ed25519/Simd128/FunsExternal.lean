/-
The functions the simd128 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- SHA-512 is sha2-hmac's as wasm32 with `simd128` compiles it (`Sha2Hmac.Simd128.Funs`).
- Every other name is a function with no `#[cfg]` on `simd128`, so it resolves, inside the
  namespace `ed25519.wasm32.simd128`, to the WebAssembly extraction's binding
  (`Ed25519.Wasm32.FunsExternal`), which its proofs cover.
-/
module
public import Aeneas
public import Ed25519.Simd128.Types
public import Ed25519.Wasm32.Funs
public import Sha2Hmac.Simd128.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ed25519.wasm32.simd128

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::new"]
def sha2_hmac.sha512.Sha512.new : Result _root_.sha2_hmac.sha512.Sha512 :=
  _root_.sha2_hmac.simd128.sha512.Sha512.new

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::update"]
def sha2_hmac.sha512.Sha512.update (hasher : _root_.sha2_hmac.sha512.Sha512)
    (data : Slice Std.U8) : Result _root_.sha2_hmac.sha512.Sha512 :=
  _root_.sha2_hmac.simd128.sha512.Sha512.update hasher data

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::finalize"]
def sha2_hmac.sha512.Sha512.finalize (hasher : _root_.sha2_hmac.sha512.Sha512) :
    Result (Array Std.U8 64#usize) :=
  _root_.sha2_hmac.simd128.sha512.Sha512.finalize hasher

end ed25519.wasm32.simd128
