/-
The relay fields of a consensus router status entry, from dir-spec:

- nonterminals-server-descriptors.md: `nickname ::= between 1 and 19 alphanumeric characters
  ([A-Za-z0-9]), case-insensitive.`
- consensus-formats.md item `r`: the identity is the base64 of the 20-byte SHA-1 of the relay's
  identity key, with trailing `=` signs removed.
- consensus-formats.md item `m`: the microdescriptor digest is the base64 of a 32-byte SHA-256,
  trailing `=` removed.
-/
import AnonRpcTor.Spec.DirVerify

namespace AnonRpcTor.Spec.Dir

/-- An ASCII letter or digit, `[A-Za-z0-9]`. -/
def isAlnum (b : Nat) : Bool :=
  (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90)

/-- A nickname: 1 to 19 ASCII letters or digits. -/
def ValidNickname (s : List Nat) : Prop :=
  1 ≤ s.length ∧ s.length ≤ 19 ∧ ∀ b ∈ s, isAlnum b = true

end AnonRpcTor.Spec.Dir
