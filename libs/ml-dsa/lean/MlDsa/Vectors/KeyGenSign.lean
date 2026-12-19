import MlDsa.Spec.Rfc9881
import MlDsa.Vectors.Harness
import MlDsa.Vectors.Verify

/-!
# Key generation and signing vectors

- NIST ACVP's ML-DSA keyGen internal projections (`vectors/acvp-keygen-{a,b}.txt`, two sets of 75
  seeds) and sigGen (`vectors/acvp-siggen-*.txt`, ten deterministic and ten hedged
  Sign_internal cases per parameter set).
- libcrux-ml-dsa's known answers (`vectors/libcrux-{pure,prehash}-*.txt`): key generation from a
  seed, hedged ML-DSA.Sign or HashML-DSA.Sign with SHAKE128 and an empty context, then
  verification of the signature just made.
- The lane's oracle cases (`vectors/oracle-sign-*.txt`): ML-DSA.Sign with contexts up to 255
  bytes and HashML-DSA.Sign with SHA-256, SHA-512 and SHAKE128, hedged and deterministic.
- RFC 9881's seed-format private keys (`vectors/rfc9881-examples.txt`), expanded to their public
  keys, with the parameter set's algorithm identifier.
-/

namespace MlDsa.Vectors

open MlDsa.Spec

/-- `rnd` as a vector field gives it: `-` is the deterministic variant's `{0}³²`. -/
def rndField (s : String) : Bytes := if s == "-" then List.replicate 32 0 else hex s

/-- ACVP keyGen: KeyGen_internal(seed) against the digests of `pk` and `sk`. -/
def acvpKeyGenSuite (file : String) (data : System.FilePath) : IO Bool := do
  let rs ← records (data / file)
  runSuite s!"ACVP keyGen ({file}, KeyGen_internal)" 75 rs fun r =>
    match KeyGen_internal (paramSet r[1]!) (hex r[2]!) with
    | some (pk, sk) =>
      if SHA3_256 pk == hex r[3]! && SHA3_256 sk == hex r[4]! then none
      else some s!"tcId {r[0]!}"
    | none => some s!"tcId {r[0]!}: no result"

/-- ACVP sigGen: Sign_internal(sk, message, rnd) against the signature's digest. -/
def acvpSigGenSuite (set : String) (data : System.FilePath) : IO Bool := do
  let rs ← records (data / s!"acvp-siggen-{set}.txt")
  runSuite s!"ML-DSA-{set} ACVP sigGen (Sign_internal)" 20 rs fun r =>
    match Sign_internal (paramSet set) (hex r[1]!) (hex r[2]!) (rndField r[3]!) with
    | some σ => if SHA3_256 σ == hex r[4]! then none else some s!"tcId {r[0]!}"
    | none => some s!"tcId {r[0]!}: no result"

/-- libcrux's known answers: KeyGen_internal(seed), then ML-DSA.Sign (or HashML-DSA.Sign with
SHAKE128) with an empty context, then ML-DSA.Verify (or HashML-DSA.Verify) on the result. -/
def libcruxSuite (pre : Bool) (set : String) (count : Nat) (data : System.FilePath) :
    IO Bool := do
  let file := s!"libcrux-{if pre then "prehash" else "pure"}-{set}.txt"
  let rs ← records (data / file)
  let P := paramSet set
  runSuite s!"ML-DSA-{set} libcrux {if pre then "HashML-DSA (SHAKE128)" else "ML-DSA"} \
    KeyGen, Sign and Verify" count rs fun r =>
    match KeyGen_internal P (hex r[1]!) with
    | none => some s!"case {r[0]!}: no key"
    | some (pk, sk) =>
      if SHA3_256 pk != hex r[2]! || SHA3_256 sk != hex r[3]! then some s!"case {r[0]!}: keys"
      else
        let M := hex r[4]!
        let rnd := hex r[5]!
        let σ := if pre then HashSign P sk M [] PreHash.SHAKE128 rnd else Sign P sk M [] rnd
        match σ with
        | none => some s!"case {r[0]!}: no signature"
        | some σ =>
          let ok := if pre then HashVerify P pk M σ [] PreHash.SHAKE128 else Verify P pk M σ []
          if SHA3_256 σ != hex r[6]! then some s!"case {r[0]!}: signature"
          else if ok != some true then some s!"case {r[0]!}: verification"
          else none

/-- The oracle's signing cases: KeyGen_internal(seed), then ML-DSA.Sign or HashML-DSA.Sign with
the case's context and `rnd`, then verification of the result. -/
def oracleSignSuite (set : String) (data : System.FilePath) : IO Bool := do
  let rs ← records (data / s!"oracle-sign-{set}.txt")
  let P := paramSet set
  runSuite s!"ML-DSA-{set} ML-DSA.Sign and HashML-DSA.Sign with contexts (oracle)" 10 rs fun r =>
    match KeyGen_internal P (hex r[3]!) with
    | none => some s!"case {r[0]!}: no key"
    | some (pk, sk) =>
      if SHA3_256 pk != hex r[8]! || SHA3_256 sk != hex r[9]! then some s!"case {r[0]!}: keys"
      else
        let (M, ctx, rnd) := (hex r[4]!, hex r[5]!, rndField r[6]!)
        let PH := preHash r[1]!
        let σ := match PH with
          | some PH => HashSign P sk M ctx PH rnd
          | none => Sign P sk M ctx rnd
        match σ with
        | none => some s!"case {r[0]!}: no signature"
        | some σ =>
          let ok := match PH with
            | some PH => HashVerify P pk M σ ctx PH
            | none => Verify P pk M σ ctx
          if !digestMatches PH r[2]! M then some s!"case {r[0]!} {r[1]!}: digest"
          else if SHA3_256 σ != hex r[7]! then some s!"case {r[0]!} {r[1]!}: signature"
          else if ok != some true then some s!"case {r[0]!}: verification"
          else none

/-- RFC 9881: each seed-format private key expands to its public key, the parameter set's OID
matches the example's AlgorithmIdentifier, and the seed re-encodes to the same octets. Malformed
seed encodings (another tag, a 31- or 33-octet seed, a trailing octet) decode to nothing. -/
def rfc9881Suite (data : System.FilePath) : IO Bool := do
  let rs ← records (data / "rfc9881-examples.txt")
  runSuite "RFC 9881 seed-format private keys" 3 rs fun r =>
    let P := paramSet r[0]!
    let priv := hex r[2]!
    let ξ := priv.drop 2
    let malformed := [[0x04, 0x20] ++ ξ, [0x80, 0x1f] ++ ξ.take 31, [0x80, 0x21] ++ ξ ++ [0],
      priv ++ [0], priv.take 33]
    let ok := Rfc9881.oid P == some (hex r[1]!) &&
      (Rfc9881.decodeSeed priv).map Rfc9881.encodeSeed == some priv &&
      malformed.all (Rfc9881.decodeSeed · == none) &&
      (Rfc9881.expandSeed P priv).map Prod.fst == some (hex r[3]!)
    if ok then none else some s!"ML-DSA-{r[0]!}"

end MlDsa.Vectors
