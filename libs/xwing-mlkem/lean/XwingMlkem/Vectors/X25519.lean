import Ecc.Spec.Montgomery
import XwingMlkem.Vectors.Harness

/-!
# X25519 vectors

The X25519 of the ecc specification (`Ecc.Spec.X25519`), which X-Wing and the hybrid KEM use, on
RFC 7748 §5.2 (both single evaluations, and the iterated test to 1,000 iterations; the
1,000,000-iteration value is a group of its own, which only the full run selects), RFC 7748 §6.1
(the Diffie-Hellman example), and
the 518 Wycheproof X25519 cases in `tests/data/x25519_wycheproof.txt`, every one of which has a
defined output because RFC 7748 X25519 rejects no input.
-/

namespace XwingMlkem.Vectors

open XwingMlkem.Spec Ecc.Spec.X25519

/-- RFC 7748 §5.2 iterated test: `k ← X25519(k, u), u ← old k`, starting from `k = u = 9`. -/
def iterate (count : Nat) : Bytes := Id.run do
  let mut k := basePoint
  let mut u := basePoint
  for _ in [0:count] do
    let k' := x25519 k u
    u := k
    k := k'
  return k

def x25519Suite (data : System.FilePath) : IO Bool := do
  let mut s : Suite := { name := "RFC 7748 §5.2 and §6.1" }
  let single := [
    ("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
     "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
     "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"),
    ("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
     "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
     "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957")]
  for (k, u, out) in single do
    s := s.check (x25519 (hex k) (hex u) == hex out) s!"§5.2 k = {k}"
  s := s.check (iterate 1 ==
    hex "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079") "§5.2 1 iteration"
  s := s.check (iterate 1000 ==
    hex "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51") "§5.2 1,000 iterations"
  let a := hex "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
  let b := hex "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
  let kA := hex "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
  let kB := hex "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
  let K := hex "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"
  s := s.check (x25519Base a == kA) "§6.1 Alice's public key"
  s := s.check (x25519Base b == kB) "§6.1 Bob's public key"
  s := s.check (x25519 a kB == K && x25519 b kA == K) "§6.1 shared secret"
  let ok1 ← s.report 7
  s := { name := "Wycheproof X25519" }
  for r in ← records (data / "x25519_wycheproof.txt") do
    let ok := (r[1]! == "valid" || r[1]! == "acceptable") && x25519 (hex r[3]!) (hex r[4]!) == hex r[5]!
    s := s.check ok s!"tcId {r[0]!} ({r[2]!})"
  let ok2 ← s.report 518
  return ok1 && ok2

/-- RFC 7748 §5.2 iterated test to 1,000,000 iterations. The x25519 crate is proved equal to this
specification, so the value holds for the crate too. -/
def x25519MillionSuite : IO Bool := do
  let mut s : Suite := { name := "RFC 7748 §5.2 1,000,000 iterations" }
  s := s.check (iterate 1000000 ==
    hex "7c3911e0ab2586fd864497297e575e6f3bc601c0883c30df5f4dd2d24f665424")
    "§5.2 1,000,000 iterations"
  s.report 1

end XwingMlkem.Vectors
