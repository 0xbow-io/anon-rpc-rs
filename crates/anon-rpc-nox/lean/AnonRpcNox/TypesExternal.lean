/-
The types the extraction leaves external, written from the Rust documentation. `check.sh` fails
when the extraction needs any other.
- `Utf8Error` reports where a byte string stops being UTF-8. No extracted function reads it, so
  the model keeps no field.
- `VecDeque<T, A>` is a growable ring buffer; its contents front to back are a list, kept within
  `usize` like Aeneas's `Vec`. The allocator holds no element state, so the model drops it.
- `ecc_field::modulus::Modulus` and `ecc_field::element::Fe` are a field's modulus and an element
  of it, from another crate. The extracted functions only hold a Curve25519 scalar in `HopKeys`
  and wipe it, so the model keeps neither value: no proof here may depend on one.
- `rng::Drbg` is the crate's deterministic generator. `check.sh` keeps the `rng` module opaque,
  because its state is SHAKE256 output from another crate, so the type is declared here without
  its fields: a proof about a caller can't depend on what the generator holds.
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

namespace anon_rpc_nox

/-- [core::str::error::Utf8Error]: where decoding stopped, which no extracted code reads. -/
@[rust_type "core::str::error::Utf8Error"]
structure core.str.error.Utf8Error where

/-- [alloc::collections::vec_deque::VecDeque]: the queue's elements, front first. -/
@[rust_type "alloc::collections::vec_deque::VecDeque"]
abbrev alloc.collections.vec_deque.VecDeque (T : Type u) (_A : Type v) : Type u :=
  { l : List T // l.length ≤ Std.Usize.max }

/-- [ecc_field::modulus::Modulus]: a modulus, its value not modelled. -/
@[rust_type "ecc_field::modulus::Modulus"]
structure ecc_field.modulus.Modulus (N : Std.Usize) where

/-- [ecc_field::element::Fe]: a field element, its value not modelled. -/
@[rust_type "ecc_field::element::Fe"]
structure ecc_field.element.Fe (F : Type _) (N : Std.Usize) where

/-- [anon_rpc_nox::rng::Drbg]: the generator, its state hidden. -/
@[rust_type "anon_rpc_nox::rng::Drbg"]
opaque rng.Drbg : Type

end anon_rpc_nox
