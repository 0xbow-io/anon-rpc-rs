/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- HMAC and its clone come from sha2-hmac's extraction under the same names. That extraction
  evaluates `SHA512_LEN`, so the definition below passes it on.
- The wipe (`src/wipe.rs`) writes zeros through `ct-wipe`, whose volatile stores, compiler fence
  and assembly barrier keep the stores in the compiled code. `wipe_bytes` is the zeros it writes:
  it fills the slice with zeros and keeps its length. `wipe_frames` zeroes the stack below its
  caller's frame, which holds no value of the model's, so it returns unit.
-/
module
public import Aeneas
public import Hkdf.Types
public import Sha2Hmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace hkdf

@[rust_const "sha2_hmac::sha512::SHA512_LEN"]
def sha2_hmac.sha512.SHA512_LEN : Result Std.Usize := ok _root_.sha2_hmac.sha512.SHA512_LEN

def wipe.wipe_bytes (bytes : Slice Std.U8) : Result (Slice Std.U8) :=
  core.slice.Slice.fill core.clone.CloneU8 bytes 0#u8

/-- `wipe_frames` writes only stack the model has no value in. -/
def wipe.wipe_frames : Result Unit := ok ()

end hkdf
