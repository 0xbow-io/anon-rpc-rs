/-
The types the extraction leaves external. `F64` is Lean's float, since Aeneas has none, a
`Utf8Error` the length of the longest UTF-8 prefix, which is all it reports here, and a
`FromUtf8Error` the bytes it refused. `Tree`, which the text parser never reads, is the unit type. A `BTreeMap` is its entries in key order, and its
iterators and entries what is left of them, as the standard library documents them.
-/
module
public import Aeneas

@[expose] public section
open Aeneas Aeneas.Std

namespace json

abbrev F64 : Type := Float

/-- `Utf8Error`: the length of the longest prefix that is UTF-8. -/
@[rust_type "core::str::error::Utf8Error"]
abbrev core.str.error.Utf8Error : Type := Std.Usize

/-- `FromUtf8Error`: the bytes that aren't UTF-8, which `into_bytes` gives back. -/
@[rust_type "alloc::string::FromUtf8Error"]
abbrev alloc.string.FromUtf8Error : Type := alloc.vec.Vec Std.U8

/-- `Tree`: a walk of a `Value`, which a parser of text never holds. -/
@[rust_type "json::tree::Tree"]
abbrev tree.Tree : Type := Unit

/-- `array::IntoIter`: the elements not yet taken, first first. -/
@[rust_type "core::array::iter::IntoIter"]
structure core.array.iter.IntoIter (T : Type _) (N : Std.Usize) where
  rest : List T

/-- `BTreeMap`: its entries, in the order of their keys, each key once. -/
@[rust_type "alloc::collections::btree::map::BTreeMap"]
structure alloc.collections.btree.map.BTreeMap (K : Type _) (V : Type _) (A : Type _) where
  entries : List (K × V)

/-- `btree_map::Iter`: the entries not yet taken, in key order. -/
@[rust_type "alloc::collections::btree::map::Iter"]
structure alloc.collections.btree.map.Iter (K : Type _) (V : Type _) where
  rest : List (K × V)

/-- `OccupiedEntry`: the map around the entry of `key`, the entries before and after it. -/
@[rust_type "alloc::collections::btree::map::entry::OccupiedEntry" (mutRegions := #[0])]
structure alloc.collections.btree.map.entry.OccupiedEntry (K : Type _) (V : Type _) (A : Type _)
    where
  before : List (K × V)
  key : K
  value : V
  after : List (K × V)

/-- `VacantEntry`: the map around the place of `key`, which it doesn't hold. -/
@[rust_type "alloc::collections::btree::map::entry::VacantEntry" (mutRegions := #[0])]
structure alloc.collections.btree.map.entry.VacantEntry (K : Type _) (V : Type _) (A : Type _)
    where
  before : List (K × V)
  key : K
  after : List (K × V)

end json
