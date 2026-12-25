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

end zstd_decoder
