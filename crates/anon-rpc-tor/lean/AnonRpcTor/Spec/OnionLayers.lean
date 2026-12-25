/-
The plaintexts of the onion service descriptor's two encrypted layers, from rend-spec-v3
"Hidden service descriptors: encryption format" (`rend-spec/hsdesc-encrypt.md`, section 2.5):

- the first layer's plaintext is padded with NUL octets to a multiple of 10000 before it is
  encrypted (section 2.5.1.1), so a client drops the NULs at its end (`unpad`);
- both layers use `Spec.OnionDesc.decrypt` (section 2.5.3) with `SECRET_DATA` the blinded key:
  the first with `STRING_CONSTANT = "hsdir-superencrypted-data"`, the second with
  `"hsdir-encrypted-data"`. With no client authorization there is no descriptor cookie, so the
  second layer's `SECRET_DATA` is the blinded key too (section 2.5.3).

Each plaintext is a document of lines that end in NL (dir-spec section 1.2); a client that finds
the last line unterminated ends it, as Arti does (`endLine`).
-/
import AnonRpcTor.Spec.OnionDesc

namespace AnonRpcTor.Spec.OnionLayers

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionAddress

/-- `"hsdir-superencrypted-data"`. -/
def SUPERENCRYPTED : List Nat := ascii "hsdir-superencrypted-data"

/-- `"hsdir-encrypted-data"`. -/
def ENCRYPTED : List Nat := ascii "hsdir-encrypted-data"

/-- The plaintext without its NUL padding: the shortest prefix followed only by NULs. -/
def unpad (l : List Nat) : List Nat :=
  l.take (((List.range (l.length + 1)).find? fun j => (l.drop j).all (· == 0)).getD l.length)

/-- The text with its last line ended. -/
def endLine (l : List Nat) : List Nat := if l.getLast? = some 10 then l else l ++ [10]

/-- The first layer's document: the deciphered `superencrypted` object, unpadded. -/
def middleText (ks : List Nat → List Nat → Nat → Nat) (blinded subcred : List Nat) (revision : Nat)
    (superencrypted : List Nat) : Option (List Nat) :=
  (OnionDesc.decrypt ks blinded subcred revision SUPERENCRYPTED superencrypted).map
    (endLine ∘ unpad)

/-- The second layer's document: the deciphered `encrypted` object. -/
def innerText (ks : List Nat → List Nat → Nat → Nat) (blinded subcred : List Nat) (revision : Nat)
    (encrypted : List Nat) : Option (List Nat) :=
  (OnionDesc.decrypt ks blinded subcred revision ENCRYPTED encrypted).map endLine

example : unpad [65, 10, 0, 0, 0] = [65, 10] := by decide
example : unpad [0, 0] = [] := by decide
example : endLine (unpad [65, 0]) = [65, 10] := by decide

end AnonRpcTor.Spec.OnionLayers
