import Ecc.Spec.PrimeField

/-!
# The Montgomery ladder and X25519

RFC 7748 §5: the x-coordinate-only Montgomery ladder on a Montgomery curve
`v² = u³ + A u² + u` over `F_p`, generic over the field and over `a24 = (A − 2) / 4` and the
scalar's bit count, and the X25519 function on Curve25519 (§4.1) with its byte encodings.

It is the one X25519 specification of the workspace: X-Wing and the MLKEM768-X25519 hybrid KEM
of `libs/xwing-mlkem/lean` use `X25519.x25519` and `X25519.basePoint`. `ecc-25519` computes the
function three ways, which this file specifies as one: `x25519` by the ladder, `x25519_base` by a
fixed-base comb on Edwards25519 (`X25519.x25519Base`), and the batch functions under one scalar
(`X25519.x25519Batch`).
-/

namespace Ecc.Spec.Montgomery

variable {p : Nat} [NeZero p]

/-- RFC 7748 §5 `cswap(swap, x_2, x_3)`: the pair swapped when `swap = 1`. The RFC's masked form
is a constant-time realization of this. -/
def cswap (swap : Nat) (a b : Fp p) : Fp p × Fp p := if swap = 1 then (b, a) else (a, b)

/-- The ladder state `(x_2, z_2, x_3, z_3, swap)` of RFC 7748 §5. -/
structure State (p : Nat) where
  x₂ : Fp p
  z₂ : Fp p
  x₃ : Fp p
  z₃ : Fp p
  swap : Nat

/-- One iteration of RFC 7748 §5's loop body for bit `k_t`:
```
swap ^= k_t; (x_2, x_3) = cswap(swap, x_2, x_3); (z_2, z_3) = cswap(swap, z_2, z_3); swap = k_t
A = x_2 + z_2, AA = A^2, B = x_2 - z_2, BB = B^2, E = AA - BB
C = x_3 + z_3, D = x_3 - z_3, DA = D * A, CB = C * B
x_3 = (DA + CB)^2, z_3 = x_1 * (DA - CB)^2, x_2 = AA * BB, z_2 = E * (AA + a24 * E)
``` -/
def step (a24 x₁ : Fp p) (kt : Nat) (st : State p) : State p :=
  let swap := st.swap ^^^ kt
  let (x₂, x₃) := cswap swap st.x₂ st.x₃
  let (z₂, z₃) := cswap swap st.z₂ st.z₃
  let A := x₂ + z₂
  let AA := A * A
  let B := x₂ - z₂
  let BB := B * B
  let E := AA - BB
  let C := x₃ + z₃
  let D := x₃ - z₃
  let DA := D * A
  let CB := C * B
  { x₃ := (DA + CB) * (DA + CB)
    z₃ := x₁ * ((DA - CB) * (DA - CB))
    x₂ := AA * BB
    z₂ := E * (AA + a24 * E)
    swap := kt }

/-- The loop `for t = bits-1 down to 0` with `remaining` iterations left, so `t = remaining − 1`. -/
def loop (a24 x₁ : Fp p) (k : Nat) : Nat → State p → State p
  | 0, st => st
  | t + 1, st => loop a24 x₁ k t (step a24 x₁ (k / 2 ^ t % 2) st)

/-- RFC 7748 §5's ladder: the u-coordinate of `[k]u` from `x_1 = u`, `x_2 = 1`, `z_2 = 0`,
`x_3 = u`, `z_3 = 1`, `swap = 0`, through `bits` iterations, a final `cswap`, and
`x_2 · z_2^(p−2)`. -/
def ladder (a24 : Fp p) (bits k : Nat) (u : Fp p) : Fp p :=
  let st := loop a24 u k bits { x₂ := 1, z₂ := 0, x₃ := u, z₃ := 1, swap := 0 }
  let (x₂, _) := cswap st.swap st.x₂ st.x₃
  let (z₂, _) := cswap st.swap st.z₂ st.z₃
  x₂ * Fp.pow z₂ (p - 2)

/-- RFC 7748 §5 `decodeLittleEndian(b, bits)`: `Σ b[i] 2^(8i)` over the first `⌈bits/8⌉`
octets. -/
def decodeLittleEndian (bits : Nat) (b : Bytes) : Nat :=
  ((b.take ((bits + 7) / 8)).zipIdx).foldl (fun acc (x, i) => acc + x.toNat * 2 ^ (8 * i)) 0

/-- RFC 7748 §5 `decodeUCoordinate(u, bits)`: when `bits` is not a multiple of 8, the unused bits
of the final octet are masked, as X25519 implementations MUST do; non-canonical values in
`[p, 2^bits)` are kept and reduce modulo `p` in the field. -/
def decodeUCoordinate (bits : Nat) (u : Bytes) : Nat :=
  let u := if bits % 8 = 0 then u
    else u.set ((bits + 7) / 8 - 1) (u.getD ((bits + 7) / 8 - 1) 0 &&& UInt8.ofNat (2 ^ (bits % 8) - 1))
  decodeLittleEndian bits u

/-- RFC 7748 §5 `encodeUCoordinate(u, bits)`: `u mod p` as `⌈bits/8⌉` little-endian octets. -/
def encodeUCoordinate (bits : Nat) (u : Fp p) : Bytes :=
  (List.range ((bits + 7) / 8)).map fun i => UInt8.ofNat (u.val / 2 ^ (8 * i) % 256)

end Ecc.Spec.Montgomery

namespace Ecc.Spec.X25519

open Montgomery

/-- RFC 7748 §4.1: `p = 2^255 − 19`. -/
def p : Nat := 2 ^ 255 - 19

instance : NeZero p := ⟨by decide⟩

/-- The base field of Curve25519. -/
abbrev F := Ecc.Spec.Fp p

/-- RFC 7748 §5: `bits = 255` for X25519. -/
def bits : Nat := 255

/-- RFC 7748 §5: `a24 = (486662 − 2) / 4 = 121665` for curve25519. -/
def a24 : Fp p := Fp.ofNat 121665

/-- RFC 7748 §5 `decodeScalar25519(k)`: the three low bits of the first octet cleared, the top
bit of the last octet cleared and its second-highest bit set, then little-endian. -/
def decodeScalar25519 (k : Bytes) : Nat :=
  let k := k.set 0 (k.getD 0 0 &&& 248)
  let k := k.set 31 (k.getD 31 0 &&& 127 ||| 64)
  decodeLittleEndian bits k

/-- RFC 7748 §5 `X25519(k, u)`: the scalar decoded by `decodeScalar25519`, the u-coordinate by
`decodeUCoordinate`, the ladder, and the 32-octet encoding. -/
def x25519 (k u : Bytes) : Bytes :=
  encodeUCoordinate bits (ladder a24 bits (decodeScalar25519 k) (Fp.ofNat (decodeUCoordinate bits u)))

/-- RFC 7748 §4.1 and §6.1: the base point `u = 9`, encoded. -/
def basePoint : Bytes := encodeUCoordinate bits (Fp.ofNat 9 : Fp p)

/-- RFC 7748 §6.1: the public key of the private key `k`, `X25519(k, 9)`. -/
def x25519Base (k : Bytes) : Bytes := x25519 k basePoint

/-- `X25519(k, u)` for every `u` of `us` under one scalar, in order: what a batch returns. -/
def x25519Batch (k : Bytes) (us : List Bytes) : List Bytes := us.map (x25519 k)

end Ecc.Spec.X25519
