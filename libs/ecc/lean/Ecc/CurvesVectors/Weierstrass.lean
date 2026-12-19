import Ecc.CurvesVectors.Harness
import Lean.Data.Json

/-!
# secp256k1 and P-256 group vectors

Domain-parameter sanity, scalar multiples of `G`, CAVP key pairs, public-key validation and the
ECC CDH primitive for P-256, and the P-256 nominal group of `draft-irtf-cfrg-concrete-hybrid-kems-04`.
-/

namespace CurvesVectors

open Ecc.Spec

def pointOf (C : Curve) (x y : Nat) : Point C.F := .affine (Fp.ofNat x) (Fp.ofNat y)

/-- Domain parameters: `G` on the curve, `nG = O`, `(n − 1)G = −G`, `(n + 1)G = G`, octet
lengths, double-and-add against `k`-fold addition for `k ≤ 32`, and the group laws on two large
multiples. `5 + 33 + 3 = 41` checks. -/
def weierstrassParams (C : Curve) (len : Nat) : M Unit := do
  check (C.onCurve C.g) "G is on the curve"
  check (C.smul C.n C.g == .infinity) "nG = O"
  check (C.smul (C.n - 1) C.g == C.neg C.g) "(n - 1)G = -G"
  check (C.smul (C.n + 1) C.g == C.g) "(n + 1)G = G"
  check (C.fieldLen = len ∧ Fp.byteLen C.n = len) "octet lengths"
  for k in List.range 33 do
    check (C.smul k C.g == C.smulByAddition k C.g) s!"smul {k} G = {k}-fold sum"
  let P := C.smul 0x1234567 C.g
  let Q := C.smul 0x89abcdef C.g
  check (C.add P Q == C.smul (0x1234567 + 0x89abcdef) C.g) "aG + bG = (a + b)G"
  check (C.add P (C.neg P) == .infinity) "P + (-P) = O"
  check (C.add P .infinity == P ∧ C.add .infinity P == P) "P + O = O + P = P"

/-- point-at-infinity.org's `kG` table: `k = <decimal>`, `x = <hex>`, `y = <hex>`; two checks per
entry (the point and its uncompressed encoding). -/
def paiTable (C : Curve) (text : String) : M Unit := do
  let mut k? : Option Nat := none
  let mut x? : Option Nat := none
  for l in lines text do
    match keyValue? l with
    | some ("k", v) => k? := v.toNat?
    | some ("x", v) => x? := hexNat? v
    | some ("y", v) =>
      match k?, x?, hexNat? v with
      | some k, some x, some y =>
        let P := C.smul k C.g
        check (P == pointOf C x y) s!"kG for k = {k}"
        check (C.encodePoint false P = 0x04 :: (integerToOctets x C.fieldLen ++ integerToOctets y C.fieldLen))
          s!"encode kG for k = {k}"
      | _, _, _ => check false s!"unparsed vector before {l}"
      k? := none; x? := none
    | _ => pure ()

/-- `k256` 0.13.4 `src/test_vectors/group.rs`: `ADD_TEST_VECTORS` are `kG` for `k = 1, 2, …` in
order, `MUL_TEST_VECTORS` are `(k, x, y)`. Every `hex!` literal is read in file order. -/
def k256Group (text : String) : M Unit := do
  let parts := text.splitOn "MUL_TEST_VECTORS"
  let lits (s : String) : List Nat :=
    ((s.splitOn "hex!(\"").drop 1).filterMap fun t => hexNat? ((t.splitOn "\"").headD "")
  let C := Secp256k1.curve
  match parts with
  | [add, mul] =>
    let addLits := lits add
    let rec pairs : List Nat → List (Nat × Nat)
      | x :: y :: rest => (x, y) :: pairs rest
      | _ => []
    for ((x, y), i) in (pairs addLits).zipIdx do
      check (C.smul (i + 1) C.g == pointOf C x y) s!"ADD {i + 1}G"
    let rec triples : List Nat → List (Nat × Nat × Nat)
      | k :: x :: y :: rest => (k, x, y) :: triples rest
      | _ => []
    for (k, x, y) in triples (lits mul) do
      check (C.smul k C.g == pointOf C x y) s!"MUL k = {hexNatOf k}"
  | _ => check false "group.rs layout"

/-- CAVP `KeyPair.rsp`: `d`, `Qx`, `Qy` with `Q = dG`. -/
def cavpKeyPair (C : Curve) (text : String) : M Unit := do
  let mut d? : Option Nat := none
  let mut x? : Option Nat := none
  for l in lines text do
    match keyValue? l with
    | some ("d", v) => d? := hexNat? v
    | some ("Qx", v) => x? := hexNat? v
    | some ("Qy", v) =>
      match d?, x?, hexNat? v with
      | some d, some x, some y => check (C.publicKey d == pointOf C x y) s!"Q = dG for d = {hexNatOf d}"
      | _, _, _ => check false s!"unparsed vector before {l}"
    | _ => pure ()

/-- CAVP `PKV.rsp`: full and partial public-key validation agree with `Result` (`h = 1`). -/
def cavpPkv (C : Curve) (text : String) : M Unit := do
  let mut x? : Option Nat := none
  let mut y? : Option Nat := none
  for l in lines text do
    match keyValue? l with
    | some ("Qx", v) => x? := hexNat? v
    | some ("Qy", v) => y? := hexNat? v
    | some ("Result", v) =>
      match x?, y? with
      | some x, some y =>
        let expect := v.startsWith "P"
        let full := (C.fullPublicKeyValidation (.affine x y)).isSome
        let part := (C.partialPublicKeyValidation (.affine x y)).isSome
        check (full == expect ∧ part == expect) s!"PKV Qx = {hexNatOf x}: expected {v}"
      | _, _ => check false s!"unparsed vector before {l}"
    | _ => pure ()

/-- CAVP ECC CDH primitive: `QIUT = dIUT G`, `Z` from the validated `QCAVS`, and the same `Z`
through SEC 1 decoding in both forms. Four checks per vector. -/
def cavpCdh (C : Curve) (text : String) : M Unit := do
  let mut fields : List (String × String) := []
  for l in lines text do
    match keyValue? l with
    | some ("ZIUT", z) =>
      let get (k : String) : Option Nat := (fields.lookup k).bind hexNat?
      match get "QCAVSx", get "QCAVSy", get "dIUT", get "QIUTx", get "QIUTy", bytes? z with
      | some qx, some qy, some d, some ux, some uy, some Z =>
        let name := s!"CDH COUNT = {(fields.lookup "COUNT").getD "?"}"
        check (C.publicKey d == pointOf C ux uy) s!"{name}: QIUT = dIUT G"
        match C.fullPublicKeyValidation (.affine qx qy) with
        | none => check false s!"{name}: QCAVS fails validation"
        | some Q =>
          check (C.cdh? d Q == some Z) s!"{name}: Z"
          check (C.ecdh? d (C.encodePoint false Q) == some Z) s!"{name}: Z from uncompressed QCAVS"
          check (C.ecdh? d (C.encodePoint true Q) == some Z) s!"{name}: Z from compressed QCAVS"
      | _, _, _, _, _, _ => check false s!"unparsed vector before {l}"
      fields := []
    | some kv => fields := kv :: fields
    | none => pure ()

/-- The fields of a hybrid-KEM appendix, one record per vector: a field starts at `name = <hex>`
and continues over following lines of hex; page headers and footers are skipped. -/
def hybridRecords (text : String) : List (List (String × String)) := Id.run do
  let mut records : List (List (String × String)) := []
  let mut current : List (String × String) := []
  for l in lines text do
    match keyValue? l with
    | some (k, v) =>
      if k = "seed" ∧ !current.isEmpty then
        records := current.reverse :: records
        current := []
      current := (k, v) :: current
    | none =>
      if isHex l then
        match current with
        | (k, v) :: rest => current := (k, v ++ l) :: rest
        | [] => pure ()
  if !current.isEmpty then records := current.reverse :: records
  return records.reverse

/-- `draft-irtf-cfrg-concrete-hybrid-kems-04` Appendix B.1 (MLKEM768-P256), the P-256 group's
part: `ek_T` and `ct_T` are the last 65 octets of the encapsulation key and ciphertext, the
group's randomness the last `Nseed = 128` octets of `randomness` (`hybrid-kems-12` Appendix A),
and `decapsulation_key_t` the private scalar. Four checks per vector. -/
def hybridB1 (text : String) : M Unit := do
  let G := P256.nominalGroup
  for r in hybridRecords text do
    let get (k : String) : Option Bytes := (r.lookup k).bind bytes?
    match get "seed", get "randomness", get "encapsulation_key", get "decapsulation_key_t",
        get "ciphertext" with
    | some seed, some rnd, some ek, some dkT, some ct =>
      let name := s!"B.1 seed {(hexOf seed).take 8}"
      check (seed.length = 32 ∧ rnd.length = 32 + G.Nseed ∧ ek.length = 1184 + G.Nelem ∧
        ct.length = 1088 + G.Nelem ∧ dkT.length = G.Nscalar) s!"{name}: lengths"
      let ekT := ek.drop (ek.length - G.Nelem)
      let ctT := ct.drop (ct.length - G.Nelem)
      let rT := rnd.drop (rnd.length - G.Nseed)
      let dT := octetsToInteger dkT
      check (G.exp G.g dT == some ekT) s!"{name}: ek_T = Exp(g, dk_T)"
      match G.randomScalar rT with
      | none => check false s!"{name}: RandomScalar(r_T) failed"
      | some skE =>
        check (G.exp G.g skE == some ctT) s!"{name}: ct_T = Exp(g, sk_E)"
        let sender := (G.exp ekT skE).bind G.elementToSharedSecret
        let receiver := (G.exp ctT dT).bind G.elementToSharedSecret
        check (sender.isSome ∧ sender == receiver ∧ sender.map List.length == some G.Nss)
          s!"{name}: ss_T agrees"
    | _, _, _, _, _ => check false s!"B.1 record unparsed: {r.map Prod.fst}"

/-- The P-256 group constants of concrete-hybrid-kems-04 §3.1.1. -/
def p256NominalConstants : M Unit := do
  let G := P256.nominalGroup
  check (G.Nseed = 128 ∧ G.Nscalar = 32 ∧ G.Nelem = 65 ∧ G.Nss = 32) "Nseed, Nscalar, Nelem, Nss"
  check (G.g = P256.curve.encodePoint false P256.curve.g) "g is G uncompressed"

end CurvesVectors
