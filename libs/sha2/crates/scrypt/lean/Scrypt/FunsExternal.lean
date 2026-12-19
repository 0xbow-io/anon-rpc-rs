/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- SHA-256, HMAC and their clones come from sha2-hmac's extraction, and PBKDF2's `block`, `derive`
  and `length_accepted` from the PBKDF2 crate's, under the same names.
- `ct_choice::barrier::hide` returns its argument. On aarch64 it is an empty assembly block that
  names the word as a register operand; elsewhere, and under Kani, it is `core::hint::black_box`.
  Either way it only hides the value from the optimizer (ct-choice's `src/barrier.rs`).
- The wipes (`src/wipe.rs`) write zeros through `ct-wipe`, whose volatile stores, compiler fence
  and assembly barrier keep the stores in the compiled code. Each is the zeros it writes:
  `wipe_bytes` fills the slice with zeros and keeps its length, and `wipe_blocks` fills the
  scratch with zero blocks and keeps its length. `wipe_frames` zeroes the stack below its
  caller's frame, which holds no value of the model's, so it returns unit.
-/
module
public import Aeneas
public import Scrypt.Types
public import Pbkdf2.Funs
public import Sha2Hmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace scrypt

@[rust_fun "ct_choice::barrier::hide"]
def ct_choice.barrier.hide (x : Std.U64) : Result Std.U64 := ok x

def wipe.wipe_bytes (bytes : Slice Std.U8) : Result (Slice Std.U8) :=
  core.slice.Slice.fill core.clone.CloneU8 bytes 0#u8

def wipe.wipe_blocks (blocks : Slice (Array (Array Std.U32 4#usize) 4#usize)) :
    Result (Slice (Array (Array Std.U32 4#usize) 4#usize)) :=
  ok (Slice.from (List.replicate blocks.length (Array.repeat 4#usize (Array.repeat 4#usize 0#u32)))
    (by simpa using blocks.length_ineq))

/-- `wipe_frames` writes only stack the model has no value in. -/
def wipe.wipe_frames : Result Unit := ok ()

end scrypt
