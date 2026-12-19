import Rsa.Spec.Conversion
import Rsa.Spec.Primitive
import Rsa.Spec.Pss
import Rsa.Spec.Pkcs1

/-!
# Signature verification (RFC 8017 sections 8.1.2 and 8.2.2)

Both verification operations output "valid signature" or "invalid signature", and
RSASSA-PKCS1-V1_5-VERIFY can also output "message too long" or "RSA modulus too short". Here
`.ok ()` is "valid signature" and each exit is a distinct `Refusal`; `Refusal.output` maps it to
the text's output. Both operations first run section 3.1's checks on the public key, because
they take "the signer's RSA public key" and section 3.1 defines a valid one: a key that fails
gives `Refusal.invalidKey`, which outputs "invalid signature".
-/

namespace Rsa.Spec

/-- Why verification didn't output "valid signature". -/
inductive Refusal where
  /-- Section 3.1: the public key fails `PublicKey.check`. -/
  | invalidKey (e : KeyError)
  /-- Sections 8.1.2 and 8.2.2 step 1: the signature isn't `k` octets. -/
  | signatureLength
  /-- Step 2b: RSAVP1 output "signature representative out of range". -/
  | representativeOutOfRange
  /-- Step 2c: I2OSP output "integer too large". -/
  | integerTooLarge
  /-- Section 8.1.2 step 4: EMSA-PSS-VERIFY output "inconsistent" at the step named. -/
  | inconsistent (r : Inconsistent)
  /-- Section 8.2.2 step 3: the encoding output "message too long". -/
  | messageTooLong
  /-- Section 8.2.2 step 3: the encoding output "intended encoded message length too short". -/
  | modulusTooShort
  /-- Section 8.2.2 step 4: `EM ≠ EM'`. -/
  | encodingMismatch
  deriving Repr, BEq, DecidableEq

/-- What sections 8.1.2 and 8.2.2 output. -/
inductive Output where
  | validSignature
  | invalidSignature
  | messageTooLong
  | modulusTooShort
  deriving Repr, BEq, DecidableEq

/-- The output a refusal stands for. -/
def Refusal.output : Refusal → Output
  | .messageTooLong => .messageTooLong
  | .modulusTooShort => .modulusTooShort
  | _ => .invalidSignature

/-- The output of a verification result. -/
def outputOf : Except Refusal Unit → Output
  | .ok () => .validSignature
  | .error r => r.output

/-- Step 2 of sections 8.1.2 and 8.2.2 up to RSAVP1: `s = OS2IP(S)` and `m = RSAVP1((n, e), s)`.
-/
def representative (K : PublicKey) (S : ByteArray) : Except Refusal Nat :=
  match rsavp1 K (os2ip S) with
  | some m => .ok m
  | none => .error .representativeOutOfRange

/-- `RSASSA-PSS-VERIFY((n, e), M, S)` (section 8.1.2) with the EMSA-PSS options `P`.

1. Length checking: if the length of the signature `S` is not `k` octets, output "invalid
   signature" and stop.
2. RSA verification: (a) `s = OS2IP(S)`; (b) `m = RSAVP1((n, e), s)`, and if RSAVP1 output
   "signature representative out of range", output "invalid signature" and stop; (c)
   `EM = I2OSP(m, emLen)` with `emLen = ⌈(modBits - 1) / 8⌉` octets, where `modBits` is the
   length in bits of `n` (`emLen` is one less than `k` if `modBits - 1` is divisible by 8 and
   equal to `k` otherwise), and if I2OSP outputs "integer too large", output "invalid
   signature" and stop.
3. EMSA-PSS verification: `Result = EMSA-PSS-VERIFY(M, EM, modBits - 1)`.
4. If `Result = "consistent"`, output "valid signature"; otherwise output "invalid signature". -/
def rsassaPssVerify (P : PssParams) (K : PublicKey) (M S : ByteArray) : Except Refusal Unit := do
  K.check.mapError .invalidKey
  -- Step 1.
  if S.size ≠ K.k then throw .signatureLength
  -- Step 2.
  let m ← representative K S
  let emLen := (K.modBits - 1 + 7) / 8
  let some EM := i2osp m emLen | throw .integerTooLarge
  -- Steps 3 and 4.
  (emsaPssVerify P M EM (K.modBits - 1)).mapError .inconsistent

/-- `RSASSA-PKCS1-V1_5-VERIFY((n, e), M, S)` (section 8.2.2) with hash function `H`.

1. Length checking: if the length of the signature `S` is not `k` octets, output "invalid
   signature" and stop.
2. RSA verification: (a) `s = OS2IP(S)`; (b) `m = RSAVP1((n, e), s)`, and if RSAVP1 outputs
   "signature representative out of range", output "invalid signature" and stop; (c)
   `EM = I2OSP(m, k)`, and if I2OSP outputs "integer too large", output "invalid signature" and
   stop.
3. EMSA-PKCS1-v1_5 encoding: `EM' = EMSA-PKCS1-V1_5-ENCODE(M, k)`. If the encoding operation
   outputs "message too long", output "message too long" and stop; if it outputs "intended
   encoded message length too short", output "RSA modulus too short" and stop.
4. Compare the encoded message `EM` and the second encoded message `EM'`. If they are the same,
   output "valid signature"; otherwise, output "invalid signature". -/
def rsassaPkcs1v15Verify (H : Hash) (K : PublicKey) (M S : ByteArray) : Except Refusal Unit := do
  K.check.mapError .invalidKey
  -- Step 1.
  if S.size ≠ K.k then throw .signatureLength
  -- Step 2.
  let m ← representative K S
  let some EM := i2osp m K.k | throw .integerTooLarge
  -- Step 3.
  let EM' ← (emsaPkcs1v15Encode H M K.k).mapError fun
    | .messageTooLong => .messageTooLong
    | .emLenTooShort => .modulusTooShort
  -- Step 4.
  if EM.data == EM'.data then pure () else throw .encodingMismatch

/-- `RSASSA-PKCS1-V1_5-VERIFY` (section 8.2.2) with `emsaPkcs1v15EncodeUnprefixed` in step 3:
the signature covers the data `D` itself, padded but not wrapped in a DigestInfo. -/
def rsassaPkcs1v15VerifyUnprefixed (K : PublicKey) (D S : ByteArray) : Except Refusal Unit := do
  K.check.mapError .invalidKey
  -- Step 1.
  if S.size ≠ K.k then throw .signatureLength
  -- Step 2.
  let m ← representative K S
  let some EM := i2osp m K.k | throw .integerTooLarge
  -- Step 3.
  let EM' ← (emsaPkcs1v15EncodeUnprefixed D K.k).mapError fun
    | .messageTooLong => .messageTooLong
    | .emLenTooShort => .modulusTooShort
  -- Step 4.
  if EM.data == EM'.data then pure () else throw .encodingMismatch

end Rsa.Spec
