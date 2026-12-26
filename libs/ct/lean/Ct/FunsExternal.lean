/-
The three functions the extraction reaches and does not define, written by hand. `check.sh` fails
when the extraction needs any other.

- `barrier::hide` (`src/barrier.rs`) returns its argument. It is an empty inline-assembly block,
  or `core::hint::black_box` on the targets without one, and only hides the value from the
  optimizer, which is why every mask `ct-choice` makes from data passes through it. The
  extraction keeps it opaque.
- `barrier::hide_in_register` returns its argument: it is `hide` on the targets where that is an
  assembly block, and its argument elsewhere.
- `u64::wrapping_neg` is `0 - x` modulo 2^64, as Rust documents it.

Both sit in the crate's namespace, so a package can import this one beside ecc-field's, which
defines its own `barrier::hide` at the root.
-/
module
public import Aeneas
public import Ct.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ct_choice

def barrier.hide (x : Std.U64) : Result Std.U64 := ok x

def barrier.hide_in_register (x : Std.U64) : Result Std.U64 := ok x

@[rust_fun "core::num::{u64}::wrapping_neg"]
def core.num.U64.wrapping_neg (x : Std.U64) : Result Std.U64 := ok ⟨ -x.bv ⟩

end ct_choice
