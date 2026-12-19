import Ecc.Spec.Ecdh
import Ecc.Spec.P256
import Ecc.Spec.P384
import Ecc.Spec.Montgomery
import XwingMlkem.Spec.MlKem.Kem
import Tls.Spec.Alert

/-!
# Key shares (RFC 9846 sections 4.3.8.2 and 7.4.2, RFC 10024)

The named groups this client offers, their `KeyShareEntry.key_exchange` encodings, and their
shared secrets.

- x25519, secp256r1 and secp384r1: RFC 9846 sections 4.3.8.2 (encodings and public-value
  validation) and 7.4.2 (the shared secret), which compute the same values as RFC 8446 sections
  4.2.8.2 and 7.4.2.
- X25519MLKEM768 (0x11EC), SecP256r1MLKEM768 (0x11EB) and SecP384r1MLKEM1024 (0x11ED): RFC 10024
  section 4, the last revision of draft-ietf-tls-ecdhe-mlkem (-05, 2026-05) published unchanged in
  substance in August 2026. Its sections 4.1 to 4.3 fix the order of the two parts per group: ML-KEM
  first for X25519MLKEM768 ("for historical reasons"), ECDHE first for the other two.

The client's private input for a group is its ECDH secret (an X25519 scalar string, or a secp
private key `d` as a big-endian integer) and, for a hybrid group, FIPS 203's 64-byte `d ‖ z`
ML-KEM key-generation seed. The server's is its ECDH secret and the 32-byte ML-KEM encapsulation
randomness `m`.

Alerts: RFC 10024 names them for the hybrid groups. Section 4.2: `illegal_parameter` for a
ciphertext of the wrong length, the only ML-KEM check the client makes, and `internal_error` for
any other ML-KEM decapsulation failure; `illegal_parameter` from the server for an encapsulation
key failing FIPS 203 section 7.2; `illegal_parameter` for an ECDHE part failing RFC 9846 section
4.3.8.2's checks. Section 4.3: `illegal_parameter` for an ECDHE secret failing section 7.4.2's,
the all-zero X25519 secret included. RFC 9846 names none for the plain groups;
they take `illegal_parameter` likewise, by the note at the end of RFC 9846 section 6 ("a message
which is syntactically correct but semantically invalid (e.g., a DHE share of p - 1 ...) MUST
terminate the connection with an "illegal_parameter" alert").
-/

namespace Tls.Spec

open Ecc.Spec
open XwingMlkem.Spec.MlKem

/-- The named groups of RFC 9846 appendix B.3.1.4 and RFC 10024 section 7 that this client
implements. -/
inductive NamedGroup where
  | secp256r1
  | secp384r1
  | x25519
  | x25519MLKEM768
  | secp256r1MLKEM768
  | secp384r1MLKEM1024
  deriving DecidableEq, Repr

namespace NamedGroup

/-- RFC 9846 appendix B.3.1.4's `secp256r1(0x0017), secp384r1(0x0018)`, `x25519(0x001D)`, and
RFC 10024 section 7's `4588 (0x11EC)`, `4587 (0x11EB)` and `4589 (0x11ED)`. -/
def code : NamedGroup → Nat
  | .secp256r1 => 0x0017
  | .secp384r1 => 0x0018
  | .x25519 => 0x001D
  | .x25519MLKEM768 => 0x11EC
  | .secp256r1MLKEM768 => 0x11EB
  | .secp384r1MLKEM1024 => 0x11ED

/-- Every group this client implements. -/
def all : List NamedGroup :=
  [.secp256r1, .secp384r1, .x25519, .x25519MLKEM768, .secp256r1MLKEM768, .secp384r1MLKEM1024]

/-- The group with code `c`, if this client implements it. -/
def ofCode? (c : Nat) : Option NamedGroup := all.find? (·.code = c)

end NamedGroup

/-- The ECDHE component of a group. -/
inductive Ecdhe where
  | x25519
  | curve (C : Curve)

/-- An ECDHE public value's length: 32 bytes for X25519 (RFC 9846 section 4.3.8.2: "32 bytes for
X25519"), `2·coordinate_length + 1` for the `UncompressedPointRepresentation`. -/
def Ecdhe.shareLength : Ecdhe → Nat
  | .x25519 => 32
  | .curve C => 2 * C.fieldLen + 1

/-- A group's parts: its ECDHE component and, for a hybrid, its ML-KEM parameter set and whether
the ML-KEM part comes first (RFC 10024 sections 4.1 to 4.3). -/
structure GroupParts where
  ecdhe : Ecdhe
  mlkem : Option ParamSet
  mlkemFirst : Bool

/-- The parts of each group: RFC 10024 section 4.1 ("the concatenation of the client's ML-KEM-768
encapsulation key and the client's X25519 ephemeral share"; "the concatenation of the secp256r1
ephemeral share and ML-KEM-768 encapsulation key"; "the concatenation of the secp384r1 ephemeral
share and the ML-KEM-1024 encapsulation key"). -/
def NamedGroup.parts : NamedGroup → GroupParts
  | .secp256r1 => ⟨.curve P256.curve, none, false⟩
  | .secp384r1 => ⟨.curve P384.curve, none, false⟩
  | .x25519 => ⟨.x25519, none, false⟩
  | .x25519MLKEM768 => ⟨.x25519, some MLKEM768, true⟩
  | .secp256r1MLKEM768 => ⟨.curve P256.curve, some MLKEM768, false⟩
  | .secp384r1MLKEM1024 => ⟨.curve P384.curve, some MLKEM1024, false⟩

/-- The two parts in wire order. -/
def orderParts (mlkemFirst : Bool) (ecdhe mlkem : ByteArray) : ByteArray :=
  if mlkemFirst then mlkem ++ ecdhe else ecdhe ++ mlkem

/-- Splits a hybrid value into its ECDHE and ML-KEM parts, given the ECDHE part's length. -/
def splitParts (mlkemFirst : Bool) (ecdheLength : Nat) (b : ByteArray) : ByteArray × ByteArray :=
  if mlkemFirst then (b.extract (b.size - ecdheLength) b.size, b.extract 0 (b.size - ecdheLength))
  else (b.extract 0 ecdheLength, b.extract ecdheLength b.size)

/-- The client's (or server's) public ECDHE value from its secret. X25519: RFC 9846 section 7.4.2,
"applying the ECDH scalar multiplication function to the secret key ... and the standard public
basepoint"; secp curves: `Q = dG` (SEC 1 section 3.2.1, `d ∈ [1, n − 1]`, `none` otherwise)
encoded as section 4.3.8.2's `UncompressedPointRepresentation`, `04 ‖ X ‖ Y` with each coordinate
padded to `coordinate_length`. -/
def ecdhePublic : Ecdhe → ByteArray → Option ByteArray
  | .x25519, k => some (ofList (X25519.x25519 k.toList X25519.basePoint))
  | .curve C, d =>
    let dn := bytesToNat d
    if 1 ≤ dn ∧ dn < C.n then some (ofList (C.encodePoint false (C.publicKey dn))) else none

/-- Section 4.3.8.2's validation of a received secp public value: exactly an
`UncompressedPointRepresentation` (`legacy_form = 4` and two `coordinate_length` coordinates),
then "(1) verify that Q is not the point at infinity (O), (2) verify that for Q = (x, y) both
integers x and y are in the correct interval, and (3) ensure that (x, y) is a correct solution to
the elliptic curve equation" (SP 800-56A section 5.6.2.3.4's partial validation; "implementors do
not need to verify membership in the correct subgroup"). -/
def decodeEcPoint (C : Curve) (b : ByteArray) : Option (Point C.F) := do
  if b.size ≠ 2 * C.fieldLen + 1 ∨ b[0]! ≠ 4 then none
  let P ← C.decodePoint? b.toList
  C.partialPublicKeyValidation P.toCandidate

/-- The ECDHE shared secret from the own secret and the peer's public value. X25519 (section
7.4.2): `X25519(k, peer)` "used raw, with no processing", refused when the peer value is not 32
bytes or the result is all zero ("Implementations MUST check whether the computed Diffie-Hellman
shared secret is the all-zero value and abort if so"). secp curves (section 7.4.2): "the
x-coordinate of the ECDH shared secret elliptic curve point represented as an octet string", of
constant length ("leading zeros ... MUST NOT be truncated"), after `decodeEcPoint`. All failures
are `illegal_parameter`: RFC 9846 names no alert for them, so the note at the end of section 6
sets it (a DHE share of p - 1 is its example of a "semantically invalid" message), and RFC 10024
sections 4.2 and 4.3 name the same alert for a hybrid's ECDHE part. -/
def ecdheShared : Ecdhe → ByteArray → ByteArray → Except AlertDescription ByteArray
  | .x25519, k, peer => do
    if peer.size ≠ 32 then throw .illegalParameter
    let z := ofList (X25519.x25519 k.toList peer.toList)
    if allZero z then throw .illegalParameter
    pure z
  | .curve C, d, peer => do
    let some Q := decodeEcPoint C peer | throw .illegalParameter
    let some z := C.cdh? (bytesToNat d) Q | throw .illegalParameter
    pure (ofList z)

/-- The client's private key share input. -/
structure ClientKey where
  /-- The X25519 scalar string or the secp private key's big-endian bytes. -/
  ecdh : ByteArray
  /-- FIPS 203 ML-KEM.KeyGen's randomness `d ‖ z` (64 bytes) for a hybrid group, else empty. -/
  mlkemSeed : ByteArray

/-- FIPS 203 ML-KEM.KeyGen_internal(d, z) on the seed `d ‖ z`: `(ek, dk)`. -/
def mlkemKeyGen (P : ParamSet) (seed : ByteArray) : Option (ByteArray × ByteArray) := do
  if seed.size ≠ 64 then none
  let (ek, dk) ← KeyGen_internal P (seed.extract 0 32).toList (seed.extract 32 64).toList
  pure (ofList ek, ofList dk)

/-- The client's `KeyShareEntry.key_exchange` for a group (RFC 9846 section 4.3.8.2, RFC 10024
section 4.1). -/
def clientShare (g : NamedGroup) (key : ClientKey) : Option ByteArray := do
  let parts := g.parts
  let e ← ecdhePublic parts.ecdhe key.ecdh
  match parts.mlkem with
  | none => pure e
  | some P =>
    let (ek, _) ← mlkemKeyGen P key.mlkemSeed
    pure (orderParts parts.mlkemFirst e ek)

/-- The server's `KeyShareEntry.key_exchange` length for a group: the ECDHE share, plus the
ML-KEM ciphertext for a hybrid (RFC 10024 section 4.2: 1120, 1153 and 1665 bytes). -/
def serverShareLength (g : NamedGroup) : Nat :=
  g.parts.ecdhe.shareLength + (match g.parts.mlkem with | some P => P.ctLen | none => 0)

/-- The client's shared secret from the server's `key_exchange` (RFC 9846 section 7.4.2, RFC
10024 sections 4.2 and 4.3). For a hybrid, RFC 10024 section 4.2: "the client MUST check if the
ciphertext length matches the selected group and abort with an illegal_parameter alert if it
fails. If ML-KEM decapsulation fails for any other reason, the connection MUST be aborted with an
internal_error alert". So the length is the client's only ML-KEM check. The ECDHE part is checked
as for the plain group; the secret is the ML-KEM shared secret then the X25519 one for
X25519MLKEM768, and the ECDHE one then the ML-KEM one for the other two. -/
def clientSharedSecret (g : NamedGroup) (key : ClientKey) (serverShare : ByteArray) :
    Except AlertDescription ByteArray := do
  let parts := g.parts
  match parts.mlkem with
  | none => ecdheShared parts.ecdhe key.ecdh serverShare
  | some P =>
    if serverShare.size ≠ serverShareLength g then throw .illegalParameter
    let (ePart, ct) := splitParts parts.mlkemFirst parts.ecdhe.shareLength serverShare
    let ssE ← ecdheShared parts.ecdhe key.ecdh ePart
    let some (_, dk) := mlkemKeyGen P key.mlkemSeed | throw .internalError
    let some ssK := Decaps P dk.toList ct.toList | throw .internalError
    pure (orderParts parts.mlkemFirst ssE (ofList ssK))

/-- The server's private key share input. -/
structure ServerKey where
  /-- The X25519 scalar string or the secp private key's big-endian bytes. -/
  ecdh : ByteArray
  /-- FIPS 203 ML-KEM.Encaps's randomness `m` (32 bytes) for a hybrid group, else empty. -/
  mlkemRandomness : ByteArray

/-- The client's `key_exchange` length for a group (RFC 10024 section 4.1: 1216, 1249 and 1665
bytes for the hybrids). -/
def clientShareLength (g : NamedGroup) : Nat :=
  g.parts.ecdhe.shareLength + (match g.parts.mlkem with | some P => P.ekLen | none => 0)

/-- The server's side, which the client's traces check against: from the client's `key_exchange`,
the server's `key_exchange` and the shared secret (RFC 10024 section 4.2: "the server MUST
perform the encapsulation key check described in Section 7.2 of [NIST-FIPS-203] on the client's
encapsulation key and abort with an illegal_parameter alert if it fails"; the server share is
the ML-KEM ciphertext then the X25519 share for X25519MLKEM768, the ECDHE share then the
ciphertext for the other two). -/
def serverKeyExchange (g : NamedGroup) (key : ServerKey) (clientShareValue : ByteArray) :
    Except AlertDescription (ByteArray × ByteArray) := do
  let parts := g.parts
  let some e := ecdhePublic parts.ecdhe key.ecdh | throw .internalError
  match parts.mlkem with
  | none => pure (e, ← ecdheShared parts.ecdhe key.ecdh clientShareValue)
  | some P =>
    if clientShareValue.size ≠ clientShareLength g then throw .illegalParameter
    let (ePart, ek) := splitParts parts.mlkemFirst parts.ecdhe.shareLength clientShareValue
    if !encapsKeyCheck P ek.toList then throw .illegalParameter
    let ssE ← ecdheShared parts.ecdhe key.ecdh ePart
    let some (ssK, ct) := Encaps P ek.toList key.mlkemRandomness.toList | throw .internalError
    pure (orderParts parts.mlkemFirst e (ofList ct), orderParts parts.mlkemFirst ssE (ofList ssK))

end Tls.Spec
