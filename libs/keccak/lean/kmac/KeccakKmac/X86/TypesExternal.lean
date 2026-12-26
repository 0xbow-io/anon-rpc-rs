/-
The standard-library types the x86_64 extraction reaches and Aeneas's library does not define,
written by hand. `check.sh` fails when the extraction needs any other.

- `__m256i` is 256 bits, held as its four 64-bit elements: element `k` is bits `64k` to
  `64k + 63`, the elements Intel's definitions of the `epi64` intrinsics index. The extraction
  applies only bitwise operations, 64-bit shifts and 64-bit inserts and extracts to it, each of
  which acts on every element alone, so the four elements are the whole value.
-/
module
public import Aeneas
public import KeccakKmac.Types
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_type "core::core_arch::x86::__m256i"]
abbrev core.core_arch.x86.__m256i : Type := Fin 4 → Std.U64
