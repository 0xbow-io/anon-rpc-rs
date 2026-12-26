import Sha2.Spec.Hmac

/-!
# HKDF (RFC 5869 section 2)

`HMAC-Hash` is `hmac H` and `HashLen` is `H.L`. RFC 5869 states its input conditions (a PRK of at
least `HashLen` octets) as requirements on the caller; the one it makes an output condition,
`L ≤ 255·HashLen`, is the `none` of `expand`.
-/

namespace Sha2.Spec.Hkdf

open Sha2.Spec

/-- `HKDF-Extract(salt, IKM)` (RFC 5869 section 2.2): `PRK = HMAC-Hash(salt, IKM)`. The salt is
optional; "if not provided, it is set to a string of HashLen zeros". -/
def extract (H : HashFunction) (salt : Option ByteArray) (IKM : ByteArray) : ByteArray :=
  hmac H (salt.getD (zeroBytes H.L)) IKM

/-- `T(1), …, T(N)` of RFC 5869 section 2.3, concatenated: `T(0)` is the empty string and
`T(i) = HMAC-Hash(PRK, T(i-1) | info | i)` with `i` a single octet. -/
def blocks (H : HashFunction) (PRK info : ByteArray) (N : Nat) : ByteArray :=
  ((List.range N).foldl
    (fun (acc : ByteArray × ByteArray) i =>
      let Ti := hmac H PRK (acc.2 ++ info ++ ByteArray.mk #[UInt8.ofNat (i + 1)])
      (acc.1 ++ Ti, Ti))
    (ByteArray.empty, ByteArray.empty)).1

/-- `HKDF-Expand(PRK, info, L)` (RFC 5869 section 2.3): `none` unless `L ≤ 255·HashLen`; else
`N = ceil(L/HashLen)`, `T = T(1) | T(2) | … | T(N)`, and `OKM` is the first `L` octets of `T`. -/
def expand (H : HashFunction) (PRK info : ByteArray) (L : Nat) : Option ByteArray :=
  if L > 255 * H.L then none
  else
    let N := (L + H.L - 1) / H.L
    some ((blocks H PRK info N).extract 0 L)

/-- HKDF (RFC 5869 section 2, its two steps in order):
`HKDF-Expand(HKDF-Extract(salt, IKM), info, L)`. -/
def hkdf (H : HashFunction) (salt : Option ByteArray) (IKM info : ByteArray) (L : Nat) :
    Option ByteArray :=
  expand H (extract H salt IKM) info L

end Sha2.Spec.Hkdf
