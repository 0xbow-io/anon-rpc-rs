/-
The functions the Android armv7 extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

- The functions that `check.sh` keeps opaque as `SHARED_OPAQUE` have no `#[cfg]` that the
  extractions tell apart, so inside the namespace `aes_gcm.armv7` their names resolve to the host
  extraction's definitions (`AesGcm.Funs`), which the host's proofs cover, and aead-ciphers'
  functions to its extraction. So do the standard library's: `u128::from_ne_bytes` and
  `to_ne_bytes` are the host's, as the target is little-endian, and `core::hint::black_box`
  returns its argument on every target.
- ct-wipe's wipes write each element's default value, as `AesGcm.FunsExternal` defines them.
  They are written again because each extraction has its own `Wipe` and `Plain` traits.
-/
module
public import Aeneas
public import AesGcm.Armv7.Types
public import AesGcm.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace aes_gcm.armv7

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Std.Array T N) : Result (Std.Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Std.Array.from l h) else fail .panic

end aes_gcm.armv7
