/-
The functions the wasm32 extraction leaves external. `String::push_str` and
`Writer::unicode_escape` have no `#[cfg]` on the target, so inside the namespace `json.wasm32`
their names resolve to the host extraction's (`Json.FunsExternal` and `Json.Funs`).
`short_escape` is stated here, arm for arm as ser.rs writes it: Aeneas prints its first string
without escaping the quote, which doesn't parse. `check.sh` fails when the extraction needs any
other.
-/
module
public import Aeneas
public import Json.Wasm32.Types
public import Json.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace json.wasm32

/-- `short_escape`: the two-character escape of `"`, `\`, `n`, `t`, `r` and `b`, and `\f` for any
other byte, as ser.rs matches them. -/
@[rust_fun "json::ser::short_escape"]
def ser.short_escape (escape : Std.U8) : Result Str :=
  match escape with
  | 34#uscalar => ok (toStr "\\\"")
  | 92#uscalar => ok (toStr "\\\\")
  | 110#uscalar => ok (toStr "\\n")
  | 116#uscalar => ok (toStr "\\t")
  | 114#uscalar => ok (toStr "\\r")
  | 98#uscalar => ok (toStr "\\b")
  | _ => ok (toStr "\\f")

end json.wasm32
