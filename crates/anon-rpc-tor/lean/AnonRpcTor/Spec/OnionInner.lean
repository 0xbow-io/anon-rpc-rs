/-
The onion service descriptor's second layer (rend-spec-v3 `hsdesc-encrypt.md`, section 2.5.2.2)
names each introduction point's keys with two certificates:

- `auth-key`: an Ed25519 certificate (cert-spec section 2.1) of type `[09]`, "signed by the
  descriptor signing key", whose certified key is the introduction point's authentication key;
- `enc-key-cert`: one of type `[0B]`, "signed by the descriptor signing key", whose certified key
  is the Ed25519 form of the `ntor` `enc-key`: the curve25519 `u` sent to the Edwards `y`, with
  sign bit 0 (`y = (u - 1) / (u + 1)`, rend-spec section 2.5.2.2 and RFC 7748 section 4.1).

A certificate verifies when it parses, names the key that signed it (the signed-with-ed25519-key
extension, cert-spec section 2.2) and that key's Ed25519 signature on every octet before the
signature holds.
-/
import AnonRpcTor.Spec.OnionDesc
import Ecc.Spec.Ed25519

namespace AnonRpcTor.Spec.OnionInner

open AnonRpcTor.Spec Ecc.Spec

/-- RFC 7748 section 4.1's birational map from the Montgomery `u` to the Edwards `y`,
`y = (u - 1) / (u + 1)`, on the 32 little-endian octets of `u` (its top bit masked, section 5)
and giving `y`'s 32 octets; none when `u = -1`, where it is undefined. -/
def edwardsY (u : List Nat) : Option (List Nat) :=
  let x : Ed25519.F := Fp.ofNat (Ed25519.leInteger (u.map UInt8.ofNat) % 2 ^ 255)
  if (x + 1).val = 0 then none
  else some ((Ed25519.leOctets (Fp.div (x - 1) (x + 1)).val 32).map UInt8.toNat)

/-- The certificate verifies under the key it names. -/
def certVerifies (b : List Nat) : Bool :=
  match Cert.parseEd b with
  | .ok c =>
    match c.signedWith with
    | some s => OnionDesc.edVerify s c.signed c.signature
    | none => false
  | .error _ => false

/-- `b` is a certificate of type `t` whose key type is 1 (Ed25519), whose subject is `subject`, and
which names `signer` as the key that signed it. -/
def CertBy (signer : List Nat) (t : Nat) (subject b : List Nat) : Prop :=
  ∃ c, Cert.parseEd b = .ok c ∧ c.certType = t ∧ c.keyType = 1 ∧ c.signedWith = some signer ∧
    c.certified = subject

/-- The auth-key certificate type, `[09]`. -/
def HS_IP_V_SIGNING : Nat := 9

/-- The enc-key-cert type, `[0B]`. -/
def HS_IP_CC_SIGNING : Nat := 11

example : certVerifies [] = false := by decide

/-- The `u` of the curve25519 base point, 9, is the Edwards base point's `y`. -/
example : edwardsY (9 :: List.replicate 31 0) = some ((Ed25519.leOctets Ed25519.gy 32).map UInt8.toNat) := by
  decide +kernel

end AnonRpcTor.Spec.OnionInner
