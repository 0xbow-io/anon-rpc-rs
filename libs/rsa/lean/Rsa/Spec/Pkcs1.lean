import Rsa.Spec.Hash

/-!
# EMSA-PKCS1-v1_5 encoding (RFC 8017 section 9.2)

Verification re-encodes the message and compares (section 8.2.2 step 3), so the encoding is all
of EMSA-PKCS1-v1_5 that verification needs. The DigestInfo value `T` is the fixed prefix of
note 1 followed by the hash value, which is the DER encoding step 2 describes for every hash
this package names.
-/

namespace Rsa.Spec

open Sha2.Spec (repeatByte)

/-- The errors section 9.2 outputs. -/
inductive EncodeError where
  /-- Step 1: "message too long". -/
  | messageTooLong
  /-- Step 3: "intended encoded message length too short". -/
  | emLenTooShort
  deriving Repr, BEq, DecidableEq

/-- `T`, the DER encoding of the DigestInfo value for the hash value `H` (section 9.2 step 2 and
note 1). -/
def digestInfo (h : HashId) (H : ByteArray) : ByteArray := h.digestInfoPrefix ++ H

/-- `EMSA-PKCS1-v1_5-ENCODE(M, emLen)` (section 9.2) with hash function `Hash`.

1. Apply the hash function to the message `M` to produce a hash value `H = Hash(M)`. If the
   hash function outputs "message too long", output "message too long" and stop.
2. Encode the algorithm ID for the hash function and the hash value into an ASN.1 value of type
   DigestInfo; `T` is its DER encoding and `tLen` the length in octets of `T`.
3. If `emLen < tLen + 11`, output "intended encoded message length too short" and stop.
4. Generate an octet string `PS` consisting of `emLen - tLen - 3` octets with hexadecimal value
   `0xff`. The length of `PS` will be at least 8 octets.
5. Concatenate `PS`, the DER encoding `T`, and other padding to form the encoded message
   `EM = 0x00 || 0x01 || PS || 0x00 || T`.
6. Output `EM`. -/
def emsaPkcs1v15Encode (Hf : Hash) (M : ByteArray) (emLen : Nat) :
    Except EncodeError ByteArray := do
  -- Step 1.
  if M.size > Hf.id.maxOctets then throw .messageTooLong
  let H := Hf.fn.hash M
  -- Step 2.
  let T := digestInfo Hf.id H
  let tLen := T.size
  -- Step 3.
  if emLen < tLen + 11 then throw .emLenTooShort
  -- Step 4.
  let PS := repeatByte 0xff (emLen - tLen - 3)
  -- Step 5.
  pure (⟨#[0x00, 0x01]⟩ ++ PS ++ ⟨#[0x00]⟩ ++ T)

/-- The encoding of section 9.2 from step 3 on, with the data `D` in place of `T`: `D` is
not a DigestInfo but the bare value the signer chose. Tor's directory documents are signed this
way: dir-spec's netdoc.md says "the signature does not include the algorithmIdentifier specified in
PKCS #1". Step 3's bound on `emLen` reads `D.size` for `tLen`. -/
def emsaPkcs1v15EncodeUnprefixed (D : ByteArray) (emLen : Nat) : Except EncodeError ByteArray := do
  -- Step 3.
  if emLen < D.size + 11 then throw .emLenTooShort
  -- Step 4.
  let PS := repeatByte 0xff (emLen - D.size - 3)
  -- Step 5.
  pure (⟨#[0x00, 0x01]⟩ ++ PS ++ ⟨#[0x00]⟩ ++ D)

end Rsa.Spec
