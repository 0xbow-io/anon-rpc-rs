/-!
# Octet strings and integers

SEC 1 v2.0 §2.3.7 and §2.3.8. RFC 8017 §4.1 (I2OSP) and §4.2 (OS2IP) define the same two
conversions, and `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1 cites OS2IP by that name.
-/

namespace Ecc.Spec

/-- An octet string, leftmost (most significant) octet first. -/
abbrev Bytes := List UInt8

/-- SEC 1 v2.0 §2.3.8 Octet-String-to-Integer Conversion: `x = Σ 2^(8(mlen−1−i)) M_i`.
RFC 8017 §4.2 OS2IP. -/
def octetsToInteger (M : Bytes) : Nat :=
  M.foldl (fun x m => 256 * x + m.toNat) 0

/-- SEC 1 v2.0 §2.3.7 Integer-to-Octet-String Conversion, action 1: `M_i = x_(mlen−1−i)`, where
`x_j` is the `j`-th base-256 digit of `x`. The routine's input condition `2^(8 mlen) > x` is
`integerToOctets?`'s; this form drops the digits above it. -/
def integerToOctets (x mlen : Nat) : Bytes :=
  (List.range mlen).map fun i => UInt8.ofNat (x / 256 ^ (mlen - 1 - i) % 256)

/-- SEC 1 v2.0 §2.3.7 with its input condition `2^(8 mlen) > x` checked: `none` where SEC 1 has
no output. RFC 8017 §4.1 I2OSP, whose "integer too large" error is `none`. -/
def integerToOctets? (x mlen : Nat) : Option Bytes :=
  if x < 2 ^ (8 * mlen) then some (integerToOctets x mlen) else none

end Ecc.Spec
