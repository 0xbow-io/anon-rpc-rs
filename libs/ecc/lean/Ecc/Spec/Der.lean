import Ecc.Spec.Ecdsa

/-!
# DER encoding of ECDSA signatures

X.509 (RFC 5280, with RFC 3279 §2.2.3 and RFC 5480 §2.2) and TLS 1.3 (RFC 8446 §4.2.3) carry an
ECDSA signature as the DER encoding of

```
Ecdsa-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }
```

DER is ITU-T X.690's basic encoding (§8) with the distinguished restrictions of §10 and §11. Only
the forms this type needs are here: the universal tags SEQUENCE (`0x30`, constructed) and INTEGER
(`0x02`), and definite lengths. The decoder accepts exactly the DER encoding of some pair of
non-negative integers and nothing else, so every signature has one encoding and a BER variant
(long-form or padded length, padded or negative integer, trailing octets) is rejected. Range
checks on `r` and `s` are ECDSA verification's (FIPS 186-5 §6.4.2 step 1).
-/

namespace Ecc.Spec.Der

open Ecdsa (Signature bitLen)

/-- X.690 §8.1.3 length octets in DER form (§10.1, "the definite form of length encoding shall be
used, encoded in the minimum number of octets"): the short form (§8.1.3.4) for lengths below
128, otherwise the long form (§8.1.3.5) with the fewest length octets. -/
def encodeLength (len : Nat) : Bytes :=
  if len < 128 then [UInt8.ofNat len]
  else
    let n := (bitLen len + 7) / 8
    UInt8.ofNat (0x80 + n) :: integerToOctets len n

/-- X.690 §8.3 contents of an INTEGER for `x ≥ 0`: the two's complement octets with the fewest
octets (§8.3.2), so a leading `0x00` exactly when the top bit of the magnitude is set, and `0x00`
for zero. -/
def encodeIntegerContents (x : Nat) : Bytes :=
  let b := integerToOctets x (if x = 0 then 1 else (bitLen x + 7) / 8)
  if (b.headD 0).toNat ≥ 0x80 then 0x00 :: b else b

/-- An X.690 §8.1.1 encoding: identifier octet, length octets, contents octets. -/
def tlv (tag : UInt8) (contents : Bytes) : Bytes :=
  tag :: (encodeLength contents.length ++ contents)

/-- The DER encoding of `Ecdsa-Sig-Value` (RFC 3279 §2.2.3): a SEQUENCE (§8.9) of the INTEGERs
`r` and `s`. -/
def encodeSignature (sig : Signature) : Bytes :=
  tlv 0x30 (tlv 0x02 (encodeIntegerContents sig.r) ++ tlv 0x02 (encodeIntegerContents sig.s))

/-- Length octets (X.690 §8.1.3) in DER form only, returning the length and the octets after
them. Rejected: the indefinite form `0x80` (§10.1), the reserved `0xff` (§8.1.3.5 c), a long form
with a leading zero octet or for a length below 128 (§10.1's minimum number of octets), and
length octets that run past the input. -/
def decodeLength? : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest =>
    if b < 0x80 then some (b.toNat, rest)
    else if b = 0x80 ∨ b = 0xff then none
    else
      let n := b.toNat - 0x80
      if rest.length < n then none
      else
        let octets := rest.take n
        let len := octetsToInteger octets
        if octets.headD 0 = 0 ∨ len < 128 then none else some (len, rest.drop n)

/-- One encoding with identifier octet `tag`: its contents and the octets after it. -/
def decodeTlv? (tag : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | t :: rest =>
    if t ≠ tag then none
    else
      match decodeLength? rest with
      | none => none
      | some (len, rest) => if rest.length < len then none else some (rest.take len, rest.drop len)

/-- The contents of a non-negative INTEGER (X.690 §8.3): at least one octet (§8.3.1), the first
nine bits not all zero and not all one when there are two or more octets (§8.3.2), and the sign
bit clear. `Ecdsa-Sig-Value`'s integers are positive, so a negative one is no signature. -/
def decodeNonNegativeInteger? (c : Bytes) : Option Nat :=
  match c with
  | [] => none
  | b₀ :: rest =>
    if b₀ ≥ 0x80 then none
    else
      match rest with
      | b₁ :: _ => if b₀ = 0 ∧ b₁ < 0x80 then none else some (octetsToInteger c)
      | [] => some b₀.toNat

/-- Decodes exactly one DER `Ecdsa-Sig-Value`: a SEQUENCE whose contents are two INTEGERs and
nothing more, with no octets after the SEQUENCE. -/
def decodeSignature? (b : Bytes) : Option Signature := do
  let (seq, after) ← decodeTlv? 0x30 b
  guard after.isEmpty
  let (rc, rest) ← decodeTlv? 0x02 seq
  let (sc, rest) ← decodeTlv? 0x02 rest
  guard rest.isEmpty
  let r ← decodeNonNegativeInteger? rc
  let s ← decodeNonNegativeInteger? sc
  pure ⟨r, s⟩

end Ecc.Spec.Der
