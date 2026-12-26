import Ecc.Spec.Weierstrass

/-!
# SEC 1 point encoding and decoding

SEC 1 v2.0 §2.3.3 Elliptic-Curve-Point-to-Octet-String and §2.3.4
Octet-String-to-Elliptic-Curve-Point, for curves over `F_p` (actions 2.2.1 and 2.4.1; the `F_2^m`
actions do not apply). SEC 1 v2.0 defines the compressed (`02`/`03`) and uncompressed (`04`)
forms and the single octet `00` for `O`; X9.62's hybrid forms (`06`/`07`) are not SEC 1 encodings
and decode as "invalid".
-/

namespace Ecc.Spec

namespace Curve

variable (C : Curve)

/-- SEC 1 v2.0 §2.3.3's `⌈(log₂ q)/8⌉`, the octet length of one coordinate. -/
def fieldLen : Nat := Fp.byteLen C.p

/-- SEC 1 v2.0 §2.3.3 Elliptic-Curve-Point-to-Octet-String Conversion, with point compression
on when `compress` is set:
1. `O` is the single octet `00`;
2. compressed: `Y ∥ X` with `Y = 02` if `ỹ_P = y_P mod 2` is `0` and `03` if it is `1` (2.2.1);
3. uncompressed: `04 ∥ X ∥ Y`.
Coordinates convert by §2.3.5 (`Fp.toOctets`). -/
def encodePoint (compress : Bool) : Point C.F → Bytes
  | .infinity => [0x00]
  | .affine x y =>
    if compress then
      (if y.val % 2 = 0 then (0x02 : UInt8) else 0x03) :: Fp.toOctets x
    else 0x04 :: (Fp.toOctets x ++ Fp.toOctets y)

/-- SEC 1 v2.0 §2.3.4 action 2.4.1: from `x_P` and `ỹ_P`, `α = x_P³ + a x_P + b`, a square root
`β` of `α` ("invalid" if there is none), and `y_P = β` if `β ≡ ỹ_P (mod 2)`, otherwise
`y_P = p − β`. As a field element `p − β` is `−β`, which is `0` for `β = 0`; no curve with a prime
order `n` and cofactor `1` has a point with `y = 0`. -/
def decompress? (x : C.F) (yTilde : Nat) : Option (Point C.F) :=
  match Fp.sqrt? (x * x * x + C.aF * x + C.bF) with
  | none => none
  | some β => some (.affine x (if β.val % 2 = yTilde then β else -β))

/-- SEC 1 v2.0 §2.3.4 Octet-String-to-Elliptic-Curve-Point Conversion. `none` is "invalid".
1. `M = 00` is `O`.
2. `M` of `⌈(log₂ q)/8⌉ + 1` octets is `Y ∥ X`: `X` converts by §2.3.6 ("invalid" unless below
   `p`), `Y` must be `02` (`ỹ_P = 0`) or `03` (`ỹ_P = 1`), and 2.4.1 recovers `y_P`.
3. `M` of `2⌈(log₂ q)/8⌉ + 1` octets is `W ∥ X ∥ Y`: `W` must be `04`, `X` and `Y` convert by
   §2.3.6, and `(x_P, y_P)` must satisfy the defining equation (3.5).
Any other octet string is outside the routine's input and is "invalid". -/
def decodePoint? (M : Bytes) : Option (Point C.F) :=
  let mlen := C.fieldLen
  if M = [0x00] then some .infinity
  else if M.length = mlen + 1 then
    match M with
    | [] => none
    | Y :: X =>
      match (Fp.ofOctets? X : Option C.F) with
      | none => none
      | some x =>
        if Y = 0x02 then C.decompress? x 0
        else if Y = 0x03 then C.decompress? x 1
        else none
  else if M.length = 2 * mlen + 1 then
    match M with
    | [] => none
    | W :: XY =>
      if W ≠ 0x04 then none
      else
        match (Fp.ofOctets? (XY.take mlen) : Option C.F),
            (Fp.ofOctets? (XY.drop mlen) : Option C.F) with
        | some x, some y => if C.satisfiesEquation x y then some (.affine x y) else none
        | _, _ => none
  else none

end Curve

end Ecc.Spec
