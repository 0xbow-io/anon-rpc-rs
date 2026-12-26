import Ecc.CurvesVectors.Harness

/-!
# Curve25519 and Edwards25519 vectors without a hash

X25519 (RFC 7748 §5.2 and §6.1, and Wycheproof), Edwards25519's domain parameters and point
encoding, and the birational map between the two curves (SP 800-186 Appendix B.1), which
checks the Montgomery ladder and the Edwards group law against each other.
-/

namespace CurvesVectors

open Ecc.Spec

/-- RFC 7748 §5.2 iterated test: `k ← X25519(k, u)`, `u ← old k`, from `k = u = 9`. -/
def iterateX25519 (count : Nat) : Bytes := Id.run do
  let mut k := X25519.basePoint
  let mut u := X25519.basePoint
  for _ in [0:count] do
    let k' := X25519.x25519 k u
    u := k
    k := k'
  return k

/-- `vectors/rfc7748/x25519.txt`: one check per `single` and `iterate` line, three per `dh`. -/
def x25519Rfc (text : String) : M Unit := do
  for l in lines text do
    if l.isEmpty ∨ l.startsWith "#" then continue
    match words l with
    | ["single", k, u, out] => check (X25519.x25519 (hex k) (hex u) == hex out) s!"§5.2 k = {k}"
    | ["iterate", n, out] => check (iterateX25519 n.toNat! == hex out) s!"§5.2 {n} iterations"
    | ["dh", a, kA, b, kB, K] =>
      let (a, kA, b, kB, K) := (hex a, hex kA, hex b, hex kB, hex K)
      check (X25519.x25519 a X25519.basePoint == kA) "§6.1 Alice's public key"
      check (X25519.x25519 b X25519.basePoint == kB) "§6.1 Bob's public key"
      check (X25519.x25519 a kB == K ∧ X25519.x25519 b kA == K) "§6.1 shared secret"
    | _ => check false s!"unparsed line {l}"

/-- Wycheproof X25519 (`tcId result flags private public shared`): RFC 7748's X25519 rejects no
input, so every case, `valid` or `acceptable`, must give `shared`. -/
def x25519Wycheproof (text : String) : M Unit := do
  for l in lines text do
    if l.isEmpty ∨ l.startsWith "#" then continue
    match words l with
    | [tcId, result, _flags, priv, pub, shared] =>
      check ((result == "valid" || result == "acceptable") &&
        X25519.x25519 (hex priv) (hex pub) == hex shared) s!"tcId {tcId} ({result})"
    | _ => check false s!"unparsed line {l}"

/-- Edwards25519's domain parameters: `G` on the curve, `[L]G` the identity, `[L + 1]G = G`,
`(0, −1)` of order 2 and small order, `G` of large order, the base point's encoding
`5866…66` (RFC 8032 §5.1) decoding back to `G`, and double-and-add against `k`-fold addition for
`k ≤ 16`. `8 + 17 = 25` checks. -/
def edwardsParams : M Unit := do
  let E := Ed25519.curve
  check (E.onCurve E.g) "G is on the curve"
  check (E.smul Ed25519.L E.g == E.identity) "[L]G = (0, 1)"
  check (E.smul (Ed25519.L + 1) E.g == E.g) "[L + 1]G = G"
  let T : Ed25519.Point := ⟨0, -1⟩
  check (E.onCurve T ∧ E.add T T == E.identity ∧ E.isSmallOrder T) "(0, -1) has order 2"
  check (!E.isSmallOrder E.g) "G is not of small order"
  let enc := Ed25519.encodePoint E.g
  check (enc == 0x58 :: List.replicate 31 0x66) "encoding of G"
  check (Ed25519.decodePoint? enc == some E.g) "decoding of G"
  check (Ed25519.decodePointLenient? enc == some E.g) "lenient decoding of G"
  for k in List.range 17 do
    check (E.smul k E.g == E.smulByAddition k E.g) s!"smul {k} G = {k}-fold sum"

/-- SP 800-186 Appendix B.1: Edwards25519's `(x, y)` maps to Curve25519's `u = (1 + y)/(1 − y)`,
and the base points correspond, so the ladder on `u = 9` with any scalar `k` gives the image of
`[k]G`. One check per scalar. -/
def montgomeryEdwards : M Unit := do
  let E := Ed25519.curve
  let scalars := [1, 2, 3, 8, 0x1234567, 2 ^ 254 + 0xabcdef, Ed25519.L - 1]
  for k in scalars do
    let P := E.smul k E.g
    let u := Fp.div (1 + P.y) (1 - P.y)
    check ((Montgomery.ladder X25519.a24 X25519.bits k (Fp.ofNat 9)).val == u.val) s!"ladder(k, 9) = u([k]G) for k = {hexNatOf k}"

end CurvesVectors
