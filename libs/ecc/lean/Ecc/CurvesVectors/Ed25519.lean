import Ecc.CurvesVectors.Harness

/-!
# Ed25519 vectors

ring 0.16.20's `ed25519_tests.txt`: RFC 8032 §7.1's TEST 1024 and TEST SHA(abc), then the 512
vectors of SUPERCOP's `sign.input` (Bernstein et al.), whose first three are RFC 8032 §7.1's
TEST 1, TEST 2 and TEST 3. And the Stellar edge cases in `vectors/ed25519/stellar-edge-cases.txt`.
-/

namespace CurvesVectors

open Ecc.Spec

/-- RFC 8032 §7.1's public keys, to name the cases that are RFC vectors. -/
def rfc8032Names : List (String × String) :=
  [("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", "RFC 8032 TEST 1"),
   ("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c", "RFC 8032 TEST 2"),
   ("fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025", "RFC 8032 TEST 3"),
   ("278117fc144c72340f67d0f2316e8386ceffbf2b2428c9c51fef7c597f1d426e", "RFC 8032 TEST 1024"),
   ("ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf", "RFC 8032 TEST SHA(abc)")]

/-- `SEED`, `PUB`, `MESSAGE`, `SIG`: four checks per vector (key generation, signing, RFC 8032
verification, Stellar verification) and one more for a flipped message bit, which both
verifications must reject. The flipped-bit check runs on the RFC vectors only, for time. -/
def ed25519Ring (sha512 : Bytes → Bytes) (text : String) : M Unit := do
  let mut fields : List (String × String) := []
  for l in lines text do
    match keyValue? l with
    | some ("SIG", sv) =>
      let get (k : String) : Option Bytes :=
        (fields.lookup k).bind fun v => if v = "\"\"" then some [] else bytes? v
      match get "SEED", get "PUB", get "MESSAGE", bytes? sv with
      | some seed, some pk, some msg, some sig =>
        let name := ((rfc8032Names.lookup (hexOf pk)).getD s!"PUB {(hexOf pk).take 16}")
        check (Ed25519.publicKey sha512 seed == pk) s!"{name}: public key"
        check (Ed25519.sign sha512 seed msg == sig) s!"{name}: signature"
        check (Ed25519.verify sha512 pk msg sig) s!"{name}: RFC 8032 verification"
        check (Ed25519.verifyStellar sha512 pk msg sig) s!"{name}: Stellar verification"
        if (rfc8032Names.lookup (hexOf pk)).isSome then
          let flipped := msg.set 0 (msg.getD 0 0 ^^^ 1)
          let flipped := if msg.isEmpty then [0x01] else flipped
          check (!Ed25519.verify sha512 pk flipped sig ∧ !Ed25519.verifyStellar sha512 pk flipped sig)
            s!"{name}: another message is rejected"
      | _, _, _, _ => check false s!"unparsed vector before {l}"
      fields := []
    | some kv => fields := kv :: fields
    | none => pure ()

/-- `stellar-edge-cases.txt`: two checks per case, the RFC 8032 verdict and Stellar's. -/
def ed25519StellarEdges (sha512 : Bytes → Bytes) (text : String) : M Unit := do
  for l in lines text do
    if l.isEmpty ∨ l.startsWith "#" then continue
    match words l with
    | ["case", name, pk, msg, sig, rfc, stellar] =>
      let (pk, msg, sig) := (hex pk, hex msg, hex sig)
      check (Ed25519.verify sha512 pk msg sig == (rfc == "accept")) s!"{name}: RFC 8032 expected {rfc}"
      check (Ed25519.verifyStellar sha512 pk msg sig == (stellar == "accept")) s!"{name}: Stellar expected {stellar}"
    | _ => check false s!"unparsed line {l}"

end CurvesVectors
