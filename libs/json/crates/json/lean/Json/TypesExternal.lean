/-
The types the extraction leaves external. `F64` is Lean's float, since Aeneas has none, and a
`Utf8Error` the length of the longest UTF-8 prefix, which is all it reports here. `Tree`, `Value`
and `Pools`, which the text parser never reads, are the unit type.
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

/-- `Tree`: a walk of a `Value`, which a parser of text never holds. -/
@[rust_type "json::tree::Tree"]
abbrev tree.Tree : Type := Unit

/-- `Value`: json's document tree, which the decoders of text never build. -/
@[rust_type "json::value::Value"]
abbrev value.Value : Type := Unit

/-- `Pools`: the buffers json keeps for building `Value`s, which the decoders of text never use. -/
@[rust_type "json::value::decode::Pools"]
abbrev value.decode.Pools : Type := Unit

end json
