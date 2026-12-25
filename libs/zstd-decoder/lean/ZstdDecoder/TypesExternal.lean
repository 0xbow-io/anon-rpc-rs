/-
The standard-library types the extraction reaches and Aeneas's library does not define, written
by hand. `check.sh` fails when the extraction needs any other.

- `MaybeUninit<T>` is a `T` that may not be written yet: `none` until a value is written, and
  `some v` once `v` is. Only `MaybeUninit::new` and `write_copy_of_slice`, which write, reach the
  extraction.

`check.sh` keeps the `wild` module opaque (its copies and loads use raw pointers), so its one type
the extraction reaches is written here too:

- `wild::Loads` holds the frame's length, the four readers, the windows left in the batch and
  the readers where the batch began. A `Reader` is its place and shift, kept here as the pair
  `(pos, shift)` because `Reader` is declared in `Types.lean`, which imports this file. The
  readers' field is `places`, as the method `Loads::readers` takes the name `readers`.
- `wild::Wild` holds the output it copies into, as the slice `Wild::new` borrows, and the
  block's literals: `src` is their bytes when they lie apart from the output (`Input` or `Held`,
  without the `SLACK` bytes past them), and `none` when they lie in the output from `placed`.
  `count`, `placed`, `ceiling`, `limit` and `len` are the Rust fields of those names; `placed`
  is `APART` for literals apart. The model's `out` is exact below the cursor and at the block's
  literals from `placed`; past the cursor the Rust's chunk copies may have written up to `SLACK`
  bytes the model leaves as they were (see FunsExternal.lean).

`check.sh` keeps the `output` module opaque too (its `Vec` grows into spare capacity, which
Aeneas's `Vec` does not model):

- `output::Out` is the spare capacity of its vector, as `Out::room` returns it. The vector's own
  length stays 0 until `Out::hold`.
-/
module
public import Aeneas
@[expose] public section
open Aeneas

namespace zstd_decoder

abbrev core.mem.maybe_uninit.MaybeUninit (T : Type _) : Type _ := Option T

structure wild.Loads where
  len : Std.Usize
  places : Std.Array (Std.Usize × Std.U32) 4#usize
  left : Std.Usize
  before : Std.Array (Std.Usize × Std.U32) 4#usize

structure wild.Wild where
  out : Aeneas.Std.Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)
  src : Option (List (core.mem.maybe_uninit.MaybeUninit Std.U8))
  count : Nat
  placed : Nat
  ceiling : Nat
  limit : Nat
  len : Nat

structure output.Out where
  spare : Aeneas.Std.Slice (core.mem.maybe_uninit.MaybeUninit Std.U8)

end zstd_decoder
