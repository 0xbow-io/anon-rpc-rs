/-
Octet strings written in hexadecimal, for the test vectors the handshake specifications are
checked on.
-/

namespace AnonRpcTor.Spec

/-- The octets of hexadecimal digits, two to an octet, either case. -/
def ofHex (s : String) : List UInt8 :=
  let d (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else (c.toLower.toNat - 'a'.toNat + 10)
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * d a + d b) :: go rest
    | _ => []
  go s.toList

end AnonRpcTor.Spec
