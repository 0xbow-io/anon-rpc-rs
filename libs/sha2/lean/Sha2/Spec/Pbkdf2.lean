import Sha2.Spec.Hmac

/-!
# PBKDF2 (RFC 8018 section 5.2)

The PRF is `HMAC-H` (RFC 8018 appendix B.1.1 lists HMAC with the SHA-2 hashes), so `hLen` is
`H.L`. RFC 8018 states the iteration count `c` as a positive integer, an input condition on the
caller; the one it makes an output condition, `dkLen ≤ (2^32 - 1)·hLen`, is the `none` of `pbkdf2`.
-/

namespace Sha2.Spec.Pbkdf2

open Sha2.Spec

/-- `INT (i)`, "a four-octet encoding of the integer i, most significant octet first" (step 3). -/
def int32 (i : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat (i / 2 ^ 24), UInt8.ofNat (i / 2 ^ 16), UInt8.ofNat (i / 2 ^ 8), UInt8.ofNat i]⟩

/-- `F (P, S, c, i) = U_1 \xor U_2 \xor … \xor U_c` (step 3), where `U_1 = PRF (P, S || INT (i))`
and `U_j = PRF (P, U_{j-1})`. The fold carries the running sum and the last `U_j`. -/
def F (H : HashFunction) (P S : ByteArray) (c i : Nat) : ByteArray :=
  let U₁ := hmac H P (S ++ int32 i)
  ((List.range (c - 1)).foldl
    (fun (acc : ByteArray × ByteArray) _ =>
      let U := hmac H P acc.2
      (xorBytes acc.1 U, U))
    (U₁, U₁)).1

/-- `T_1 || T_2 || … || T_l` with `T_i = F (P, S, c, i)` (steps 3 and 4). -/
def blocks (H : HashFunction) (P S : ByteArray) (c l : Nat) : ByteArray :=
  (List.range l).foldl (fun T i => T ++ F H P S c (i + 1)) ByteArray.empty

/-- `PBKDF2 (P, S, c, dkLen)` (RFC 8018 section 5.2). Step 1: if `dkLen > (2^32 - 1)·hLen`, output
"derived key too long" (`none`) and stop. Step 2: `l = CEIL (dkLen / hLen)`. Steps 3 to 5: the
derived key is `T_1 || T_2 || … || T_l<0..r-1>`, the first `dkLen` octets of the blocks. -/
def pbkdf2 (H : HashFunction) (P S : ByteArray) (c dkLen : Nat) : Option ByteArray :=
  if dkLen > (2 ^ 32 - 1) * H.L then none
  else
    let l := (dkLen + H.L - 1) / H.L
    some ((blocks H P S c l).extract 0 dkLen)

end Sha2.Spec.Pbkdf2
