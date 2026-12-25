/-
The field lines a `ResponseHead` holds, as a list of (name, value) octet strings. A field keeps
four offsets into the head's copy of its bytes; `ResponseHead::name_is`, `value_at`, `header` and
`headers` read the octets between them with `bytes.get(start..end)`, which is `None` for a range
out of the bytes, and then `unwrap_or_default`. `fieldList` reads them the same way, so the
parser's theorem can say which fields a head holds and the framing's theorem can be stated over
them.
-/
import Http1.Funs
open Aeneas Aeneas.Std

namespace http1

/-- `bytes.get(start..end)`: the octets from `start` to `end`, where the range lies in `bytes`. -/
def octetsIn (bytes : List Std.U8) (start stop : Nat) : Option (List Std.U8) :=
  if start ≤ stop ∧ stop ≤ bytes.length then some ((bytes.drop start).take (stop - start))
  else none

/-- A field's name and value, each empty where its range lies outside the head's bytes. -/
def fieldOctets (bytes : List Std.U8) (f : head.Field) : List Std.U8 × List Std.U8 :=
  ((octetsIn bytes f.name_start.val f.name_end.val).getD [],
    (octetsIn bytes f.value_start.val f.value_end.val).getD [])

/-- The head's field lines in order. -/
def head.ResponseHead.fieldList (h : head.ResponseHead) : List (List Std.U8 × List Std.U8) :=
  h.fields.val.map (fieldOctets h.bytes.val)

end http1
