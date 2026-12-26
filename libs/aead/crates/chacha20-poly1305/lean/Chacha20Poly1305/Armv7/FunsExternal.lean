/-
The functions the Android armv7 extraction leaves external, written by hand. `check.sh` fails
when the extraction needs any other.

- The target has no SIMD keystream, so ChaCha20 runs the portable one, and Poly1305 the
  `Limbs26` accumulator, as on wasm32.
- The functions that `check.sh` keeps opaque as `SHARED_OPAQUE`, `pad_block` and `Limbs26` have
  no `#[cfg]` that the extractions tell apart, so inside the namespace
  `chacha20_poly1305.armv7` their names resolve to the host extraction's definitions
  (`Chacha20Poly1305.Funs`), which the host's proofs cover, and aead-ciphers' functions to its
  extraction.
- ct-wipe's wipes write each element's default value and its `Secret` holds its value, as
  `Chacha20Poly1305.FunsExternal` defines them. They are written again because each extraction
  has its own `Wipe` and `Plain` traits.
-/
module
public import Aeneas
public import Chacha20Poly1305.Armv7.Types
public import Chacha20Poly1305.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace chacha20_poly1305.armv7

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Std.Array T N) : Result (Std.Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Std.Array.from l h) else fail .panic

@[rust_fun "ct_wipe::secret::{ct_wipe::secret::Secret<@T>}::new"]
def ct_wipe.secret.Secret.new {T : Type _} (_ : ct_wipe.wipe.Wipe T) (x : T) :
    Result (ct_wipe.secret.Secret T) :=
  ok x

@[rust_fun
  "ct_wipe::secret::{core::ops::deref::Deref<ct_wipe::secret::Secret<@T>, @T>}::deref"]
def ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref {T : Type _} (_ : ct_wipe.wipe.Wipe T)
    (x : ct_wipe.secret.Secret T) : Result T :=
  ok x
end chacha20_poly1305.armv7
