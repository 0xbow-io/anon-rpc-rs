/-
The functions the Android aarch64 extraction leaves external, written by hand. `check.sh` fails
when the extraction needs any other.

- The functions that `check.sh` keeps opaque as `SHARED_OPAQUE`, the `aes::armv8` module,
  `ctr`'s aarch64 functions, `block::first_keys`, `Aes::new` and `Aes::encrypt1` have no `#[cfg]`
  that the host and this extraction tell apart, so inside the namespace `aes_gcm.android` their
  names resolve to the host extraction's definitions (`AesGcm.Funs`), which the host's proofs
  cover. The feature check `aes::armv8::available` is the host's too: it reads the opaque
  `cpuHasAes`, so the model knows nothing of the CPU. So are the standard library's:
  `u64::from_ne_bytes` and `to_ne_bytes` are the host's, as both targets are little-endian.
- ct-wipe's wipes write each element's default value, as `AesGcm.FunsExternal` defines them.
  They are written again because each extraction has its own `Wipe` and `Plain` traits.
-/
module
public import Aeneas
public import AesGcm.Android.Types
public import AesGcm.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace aes_gcm.android

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Std.Array T N) : Result (Std.Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Std.Array.from l h) else fail .panic

end aes_gcm.android
