import Rsa.Spec.Hash

/-!
# EMSA-PSS verification (RFC 8017 section 9.1.2)

EMSA-PSS has three options (section 9.1): the hash function `Hash`, the mask generation function
`MGF`, and the salt length `sLen`. RFC 8017 defines one mask generation function, MGF1
(appendix B.2.1), so `PssParams` names MGF1's hash; `RSASSA-PSS-params` does the same
(appendix A.2.3). Each "inconsistent" exit of section 9.1.2 is a distinct `Inconsistent`
constructor, so a vector can name the step that refused it.
-/

namespace Rsa.Spec

open Sha2.Spec (mgf1 xorBytes zeroBytes)

/-- The EMSA-PSS options (section 9.1): `Hash` is `hash`, `MGF` is MGF1 over `mgfHash`, and the
salt is `sLen` octets. -/
structure PssParams where
  hash : Hash
  mgfHash : Hash
  sLen : Nat

/-- The step of section 9.1.2 that output "inconsistent". -/
inductive Inconsistent where
  /-- Step 1: `M` is longer than the hash function's input limit. -/
  | messageTooLong
  /-- Step 3: `emLen < hLen + sLen + 2`. -/
  | emLenTooShort
  /-- Step 4: the rightmost octet of `EM` isn't `0xbc`. -/
  | trailer
  /-- Step 6: the leftmost `8emLen - emBits` bits of the leftmost octet of `maskedDB` aren't all
  zero. -/
  | maskedDbTopBits
  /-- Step 7: MGF1 output "mask too long" (appendix B.2.1 step 1). -/
  | maskTooLong
  /-- Step 10, first condition: the `emLen - hLen - sLen - 2` leftmost octets of `DB` aren't
  all zero. -/
  | paddingNonzero
  /-- Step 10, second condition: the octet at position `emLen - hLen - sLen - 1` of `DB` (the
  leftmost position is position 1) isn't `0x01`. -/
  | separator
  /-- Step 14: `H ≠ H'`. -/
  | hashMismatch
  deriving Repr, BEq, DecidableEq

/-- `EMSA-PSS-VERIFY(M, EM, emBits)` (section 9.1.2): `.ok ()` is "consistent". `EM` is the
encoded message, `emLen = ⌈emBits / 8⌉` octets, and `emBits` is the maximal bit length of
`OS2IP(EM)`.

1. If the length of `M` is greater than the input limitation for the hash function, output
   "inconsistent" and stop.
2. `mHash = Hash(M)`, an octet string of length `hLen`.
3. If `emLen < hLen + sLen + 2`, output "inconsistent" and stop.
4. If the rightmost octet of `EM` does not have hexadecimal value `0xbc`, output "inconsistent"
   and stop.
5. `maskedDB` is the leftmost `emLen - hLen - 1` octets of `EM`, and `H` the next `hLen` octets.
6. If the leftmost `8emLen - emBits` bits of the leftmost octet in `maskedDB` are not all equal
   to zero, output "inconsistent" and stop.
7. `dbMask = MGF(H, emLen - hLen - 1)`.
8. `DB = maskedDB \xor dbMask`.
9. Set the leftmost `8emLen - emBits` bits of the leftmost octet in `DB` to zero.
10. If the `emLen - hLen - sLen - 2` leftmost octets of `DB` are not zero or if the octet at
    position `emLen - hLen - sLen - 1` (the leftmost position is "position 1") does not have
    hexadecimal value `0x01`, output "inconsistent" and stop.
11. `salt` is the last `sLen` octets of `DB`.
12. `M' = (0x)00 00 00 00 00 00 00 00 || mHash || salt`, an octet string of length
    `8 + hLen + sLen` with eight initial zero octets.
13. `H' = Hash(M')`, an octet string of length `hLen`.
14. If `H = H'`, output "consistent"; otherwise output "inconsistent". -/
def emsaPssVerify (P : PssParams) (M EM : ByteArray) (emBits : Nat) :
    Except Inconsistent Unit := do
  let hLen := P.hash.hLen
  let sLen := P.sLen
  let emLen := (emBits + 7) / 8
  -- Step 1.
  if M.size > P.hash.id.maxOctets then throw .messageTooLong
  -- Step 2.
  let mHash := P.hash.fn.hash M
  -- Step 3.
  if emLen < hLen + sLen + 2 then throw .emLenTooShort
  -- Step 4.
  if EM.get! (emLen - 1) ≠ 0xbc then throw .trailer
  -- Step 5.
  let maskedDB := EM.extract 0 (emLen - hLen - 1)
  let H := EM.extract (emLen - hLen - 1) (emLen - 1)
  -- Step 6: the leftmost `t` bits of an octet are its value divided by `2^(8 - t)`.
  let t := 8 * emLen - emBits
  if (maskedDB.get! 0).toNat / 2 ^ (8 - t) ≠ 0 then throw .maskedDbTopBits
  -- Step 7.
  let some dbMask := mgf1 P.mgfHash.fn H (emLen - hLen - 1) | throw .maskTooLong
  -- Step 8.
  let DB := xorBytes maskedDB dbMask
  -- Step 9: clearing the leftmost `t` bits keeps the octet's value modulo `2^(8 - t)`.
  let DB := DB.set! 0 (UInt8.ofNat ((DB.get! 0).toNat % 2 ^ (8 - t)))
  -- Step 10.
  let psLen := emLen - hLen - sLen - 2
  if (DB.extract 0 psLen).data.any (· ≠ 0) then throw .paddingNonzero
  if DB.get! psLen ≠ 0x01 then throw .separator
  -- Step 11.
  let salt := DB.extract (DB.size - sLen) DB.size
  -- Step 12.
  let M' := zeroBytes 8 ++ mHash ++ salt
  -- Step 13.
  let H' := P.hash.fn.hash M'
  -- Step 14.
  if H.data == H'.data then pure () else throw .hashMismatch

end Rsa.Spec
