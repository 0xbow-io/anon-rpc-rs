import X509

/-!
# Evaluating one vector line

A line is a kind followed by `key=value` fields; `#` starts a comment line. Bytes are hex, `-`
for the empty string; a list is hex items joined by `,`, `-` for the empty list. A `result` is
`ok`, the name of the one refusal expected (`errorName`: the `Error` constructor, then the
inner constructors, joined by `.`), or `refuse` when the source states only that the input is
refused, which any refusal matches.

* `der in result`: `Der.decode`, and on success `Value.encode` must give `in` back.
* `cert in result`: `Certificate.decode` and `Extensions.decode`.
* `anchor in result`: `Certificate.decode` and `TrustAnchor.ofCertificate`.
* `spki in result`: a `SubjectPublicKeyInfo` and `PublicKey.decode`.
* `sig spki alg data sig result`: `verifySignature` of `data` under the key, the
  `AlgorithmIdentifier` and the BIT STRING element `sig`.
* `selfsigned in result`: a certificate's signature under its own subject public key.
* `path anchor certs time result`: `validatePath` (RFC 5280 §6.1) from the trust anchor
  certificate over `certs`, the anchor's child first.
* `server ee inter anchors [mtc …] (dns | ip) [applied] time result`: `verifyServer`. `applied`
  is a NameConstraints value every anchor of the line carries beside its own. `mtc` is a Merkle
  Tree CA certificate (`MtcCa.ofCertificate`) trusted beside `anchors`, extended by `cosigners`
  (`id:spki:alg` items), `required` and `quorumof` (cosigner IDs joined by `+`), `quorum`,
  `subtrees` (`log:start:end:hash` items) and `revoked` (`lo:hi` items, decimal).
* `dnsref presented reference result`: RFC 9525 §6.3 matching, `true`, `false`, or `malformed`
  when either identifier isn't a DNS name the profile reads.
* `dnsconstraint role name base result`: a `dNSName` against a permitted or excluded subtree,
  `true`, `false` or `malformed` (a malformed constraint, or a presented name the profile can't
  read, which `within` must then treat conservatively).
* `ipconstraint addr base result`: an `iPAddress` against an address-and-mask subtree read by
  the `GeneralSubtree` decoder, `true`, `false` or `malformed`.
* `mtcvalid start end result`, `mtccover start end left right`: draft-ietf-plants-merkle-tree-
  certs-09 §4.1 and §4.5.1 on single inputs.
* `mtcaccumulated which max digest`: Appendix C.1's accumulated vectors over trees of up to `max`
  entries, with C.1.2's and C.1.3's negative checks on every proof.
-/

namespace X509.Vectors

open X509.Spec X509.Spec.Mtc
open X509.Spec.Der (Bytes DateTime decodeGeneralizedTime encodeTlv tagSequence ctx natToOctets)

abbrev Fields := List (String × String)

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Except String Bytes := do
  if s == "-" then return []
  let cs := s.toList.toArray
  if cs.size % 2 ≠ 0 then throw s!"odd-length hex '{s.take 40}'"
  let mut out : Array UInt8 := Array.mkEmpty (cs.size / 2)
  for i in [0:cs.size / 2] do
    match hexDigit? cs[2 * i]!, hexDigit? cs[2 * i + 1]! with
    | some hi, some lo => out := out.push (UInt8.ofNat (16 * hi + lo))
    | _, _ => throw s!"bad hex digit in '{s.take 40}'"
  return out.toList

def parseHexList (s : String) : Except String (List Bytes) :=
  if s == "-" then pure [] else (s.splitOn ",").mapM parseHex

def toHex (b : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  b.foldl (fun acc x => acc.push digits[x.toNat / 16]! |>.push digits[x.toNat % 16]!) ""

def parseFields (words : List String) : Except String Fields :=
  words.mapM fun w =>
    match w.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad field '{w.take 40}'"

def Fields.str (fs : Fields) (k : String) : Except String String :=
  match fs.lookup k with
  | some v => pure v
  | none => throw s!"missing field '{k}'"

def Fields.hex (fs : Fields) (k : String) : Except String Bytes := do parseHex (← fs.str k)

def Fields.nat (fs : Fields) (k : String) : Except String Nat := do
  let v ← fs.str k
  let some n := v.toNat? | throw s!"field '{k}' is not a number: '{v}'"
  pure n

def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"not a number: '{s}'"

/-- `YYYYMMDDHHMMSS`, read as a GeneralizedTime. -/
def parseTime (s : String) : Except String DateTime :=
  match decodeGeneralizedTime ((s ++ "Z").toList.map fun c => UInt8.ofNat c.toNat) with
  | .ok t => pure t
  | .error _ => throw s!"bad time '{s}'"

/-- An error as its constructors' names, outermost first, joined by `.`. -/
def errorName (e : Error) : String :=
  let s := (repr e).pretty 100000
  let spaced := s.map fun c => if c == '(' || c == ')' || c == '\n' then ' ' else c
  let toks := (spaced.splitOn " ").filter (· ≠ "")
  ".".intercalate (toks.map fun t => (t.splitOn ".").getLastD t)

def verdict {α : Type} : Except Error α → String
  | .ok _ => "ok"
  | .error e => errorName e

structure Outcome where
  kind : String
  got : String
  failure : Option String
  deriving Inhabited

/-- `refuse` matches every refusal; anything else must be equal. -/
def judge (kind expected got : String) : Outcome :=
  let ok := expected == got || (expected == "refuse" && got != "ok")
  ⟨kind, got, if ok then none else some s!"expected {expected}, got {got}"⟩

def ascii (s : String) : Bytes := s.toList.map fun c => UInt8.ofNat c.toNat

/-! ## Certificates, keys and paths -/

def decodeAnchor (b : Bytes) : Except Error TrustAnchor :=
  Certificate.decode b >>= TrustAnchor.ofCertificate

def decodeParsed (b : Bytes) : Except Error Parsed :=
  Certificate.decode b >>= Parsed.decode

/-- A Merkle Tree CA's configuration as a line gives it: the CA certificate and additions. -/
structure MtcConfig where
  ca : Bytes
  cosigners : List (Bytes × Bytes × Bytes)
  required : Option (List Bytes)
  quorum : Option Nat
  quorumOf : Option (List Bytes)
  subtrees : List TrustedSubtree
  revoked : List (Nat × Nat)

def parseIds (s : String) : Except String (List Bytes) :=
  if s == "-" then pure [] else (s.splitOn "+").mapM parseHex

def parseMtc (fs : Fields) : Except String (Option MtcConfig) := do
  let some ca := fs.lookup "mtc" | return none
  let items (k : String) : List String :=
    match fs.lookup k with
    | none | some "-" => []
    | some v => v.splitOn ","
  let cosigners ← (items "cosigners").mapM fun c => do
    match c.splitOn ":" with
    | [i, s, a] => pure (← parseHex i, ← parseHex s, ← parseHex a)
    | _ => throw s!"bad cosigner '{c.take 40}'"
  let subtrees ← (items "subtrees").mapM fun c => do
    match c.splitOn ":" with
    | [l, s, e, h] => pure ⟨← parseNat l, ← parseNat s, ← parseNat e, ← parseHex h⟩
    | _ => throw s!"bad subtree '{c.take 40}'"
  let revoked ← (items "revoked").mapM fun c => do
    match c.splitOn ":" with
    | [lo, hi] => pure (← parseNat lo, ← parseNat hi)
    | _ => throw s!"bad range '{c}'"
  pure (some {
    ca := ← parseHex ca, cosigners, subtrees, revoked
    required := ← (fs.lookup "required").mapM parseIds
    quorum := ← (fs.lookup "quorum").mapM parseNat
    quorumOf := ← (fs.lookup "quorumof").mapM parseIds })

def MtcConfig.build (m : MtcConfig) : Except Error MtcCa := do
  let ca ← MtcCa.ofCertificate (← Certificate.decode m.ca)
  let extra ← m.cosigners.mapM fun (i, s, a) => do
    pure (⟨i, ← parseAll spki s, ← parseAll algorithmIdentifier a⟩ : Cosigner)
  pure { ca with
    cosigners := ca.cosigners ++ extra
    policy := {
      required := m.required.getD ca.policy.required
      quorum := m.quorum.getD ca.policy.quorum
      quorumOf := m.quorumOf.getD ca.policy.quorumOf }
    trustedSubtrees := ca.trustedSubtrees ++ m.subtrees
    revoked := ca.revoked ++ m.revoked }

def evalServer (fs : Fields) : Except String Outcome := do
  let time ← parseTime (← fs.str "time")
  let ee ← fs.hex "ee"
  let inter ← parseHexList ((fs.lookup "inter").getD "-")
  let anchors ← parseHexList ((fs.lookup "anchors").getD "-")
  let ref ← match fs.lookup "dns", fs.lookup "ip" with
    | some d, none => ReferenceId.dns <$> parseHex d
    | none, some i => ReferenceId.ip <$> parseHex i
    | _, _ => throw "one of dns and ip"
  let mtc ← parseMtc fs
  let applied ← (fs.lookup "applied").mapM parseHex
  let r : Except Error Unit := do
    let mut tas ← anchors.mapM decodeAnchor
    if let some a := applied then
      let nc ← NameConstraints.decode a
      tas := tas.map fun t => { t with applied := some nc }
    if let some m := mtc then
      tas := tas ++ [← TrustAnchor.ofMtcCa (← m.build)]
    verifyServer tas ee inter time ref
  pure (judge "server" (← fs.str "result") (verdict r))

def evalPath (fs : Fields) : Except String Outcome := do
  let time ← parseTime (← fs.str "time")
  let anchor ← fs.hex "anchor"
  let certs ← parseHexList (← fs.str "certs")
  let r : Except Error Unit := do
    validatePath (← decodeAnchor anchor) (← certs.mapM decodeParsed) time
  pure (judge "path" (← fs.str "result") (verdict r))

def evalSig (fs : Fields) : Except String Outcome := do
  let s ← fs.hex "spki"
  let a ← fs.hex "alg"
  let d ← fs.hex "data"
  let g ← fs.hex "sig"
  let r : Except Error Unit := do
    let key ← PublicKey.decode (← parseAll spki s)
    verifySignature key (← parseAll algorithmIdentifier a) d (← parseAll bitString g)
  pure (judge "sig" (← fs.str "result") (verdict r))

def evalSelfSigned (fs : Fields) : Except String Outcome := do
  let b ← fs.hex "in"
  let r : Except Error Unit := do
    let c ← Certificate.decode b
    verifySignature (← PublicKey.decode c.tbs.spki) c.signatureAlgorithm c.tbs.encoding
      c.signatureValue
  pure (judge "selfsigned" (← fs.str "result") (verdict r))

def evalDer (fs : Fields) : Except String Outcome := do
  let b ← fs.hex "in"
  let got := match Der.decode b with
    | .ok v => if v.encode == b then "ok" else s!"re-encoded as {toHex v.encode}"
    | .error e => errorName (.der e)
  pure (judge "der" (← fs.str "result") got)

/-! ## Names -/

def evalDnsRef (fs : Fields) : Except String Outcome := do
  let p ← fs.hex "presented"
  let r ← fs.hex "reference"
  let got := match referenceDnsName? r with
    | none => "malformed"
    | some r =>
      if !validPresentedDns p then
        if dnsMatches p r then "invalid presented name matched" else "malformed"
      else toString (dnsMatches p r)
  pure (judge "dnsref" (← fs.str "result") got)

def evalDnsConstraint (fs : Fields) : Except String Outcome := do
  let role ← fs.str "role"
  let permittedRole ← if role == "permitted" then pure true
    else if role == "excluded" then pure false else throw s!"bad role '{role}'"
  let n ← fs.hex "name"
  let b ← fs.hex "base"
  let got := match within Bounds.profile permittedRole (.dnsName n) (.dnsName b) with
    | .error .dnsConstraintMalformed => "malformed"
    | .error e => errorName e
    | .ok none => "unsupported"
    | .ok (some v) =>
      if !validPresentedDns n then
        if v == !permittedRole then "malformed" else "invalid name not refused"
      else toString v
  pure (judge s!"dnsconstraint-{role}" (← fs.str "result") got)

def evalIpConstraint (fs : Fields) : Except String Outcome := do
  let a ← fs.hex "addr"
  let b ← fs.hex "base"
  let subtree := encodeTlv tagSequence (encodeTlv (ctx 7) b)
  let got := match parseAll generalSubtree subtree with
    | .error .ipMask | .error .ipAddressLength => "malformed"
    | .error e => errorName e
    | .ok (.ipAddress base) => toString (ipWithin a base)
    | .ok _ => "not an iPAddress"
  pure (judge "ipconstraint" (← fs.str "result") got)

/-! ## Merkle trees (draft-ietf-plants-merkle-tree-certs-09 Appendix C) -/

/-- SHA-256 over a sequence of chunks through the specification's compression function, with
FIPS 180-4 §5.1.1's padding: the accumulated vectors hash tens of megabytes. -/
structure Stream where
  state : ByteArray
  buffer : ByteArray
  length : Nat

def Stream.init : Stream :=
  ⟨⟨#[0x6a, 0x09, 0xe6, 0x67, 0xbb, 0x67, 0xae, 0x85, 0x3c, 0x6e, 0xf3, 0x72, 0xa5, 0x4f, 0xf5,
    0x3a, 0x51, 0x0e, 0x52, 0x7f, 0x9b, 0x05, 0x68, 0x8c, 0x1f, 0x83, 0xd9, 0xab, 0x5b, 0xe0,
    0xcd, 0x19]⟩, .empty, 0⟩

def Stream.update (s : Stream) (b : ByteArray) : Stream := Id.run do
  let mut buf := s.buffer ++ b
  let mut st := s.state
  let blocks := buf.size / 64
  for i in [0:blocks] do
    st := Sha2.Spec.Bytes.sha256Compress st (buf.extract (64 * i) (64 * i + 64))
  buf := buf.extract (64 * blocks) buf.size
  return ⟨st, buf, s.length + b.size⟩

def Stream.finish (s : Stream) : Bytes :=
  let padLen := (55 - s.length % 64 + 64) % 64
  let tail : ByteArray := ⟨(#[0x80] ++ Array.replicate padLen 0 ++
    (natToOctets (8 * s.length) 8).toArray)⟩
  (s.update tail).state.data.toList

def leafValue (i : Nat) : Bytes := [UInt8.ofNat i]

/-- `MTH(D[a:b])` for every `0 ≤ a ≤ b ≤ max`, from RFC 9162 §2.1.1's recursion: the CA-side
node hashes the proofs are generated from. -/
def nodeTable (max : Nat) : Array (Array Bytes) := Id.run do
  let mut t : Array (Array Bytes) := Array.replicate (max + 1) #[]
  for a in [0:max + 1] do
    t := t.set! a (Array.replicate (max + 1 - a) [])
  for len in [0:max + 1] do
    for a in [0:max + 1 - len] do
      let h := if len = 0 then sha256 []
        else if len = 1 then sha256 (0x00 :: leafValue a)
        else
          let k := splitPoint len
          sha256 (0x01 :: (t[a]![k]! ++ t[a + k]![len - k]!))
      t := t.set! a (t[a]!.set! len h)
  return t

def nodeOf (t : Array (Array Bytes)) (a b : Nat) : Bytes := t[a]![b - a]!

/-- Evaluates `f` on each item on `threads` dedicated tasks, keeping the order. -/
def parallelMap {α β : Type} [Inhabited α] [Inhabited β] (threads : Nat) (xs : Array α) (f : α → β) :
    Array β :=
  let shards := (List.range threads).map fun s =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range xs.size).filterMap fun i => if i % threads = s then some (i, f xs[i]!) else none
  let pairs := (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  pairs.map (·.2)

def hexLine (s : String) (proof : List Bytes) : String :=
  proof.foldl (fun acc p => acc ++ " " ++ toHex p) s

/-- A proof's octets cut and extended as C.1.2 steps 3 and 4 and C.1.3 steps 3 and 4 say. -/
def mangled (proof : List Bytes) : List Bytes :=
  let flat := proof.flatten
  (if flat.isEmpty then [] else [flat.dropLast, flat.take (flat.length - 32)]) ++
    [flat ++ [0x42], flat ++ List.replicate 32 0x42]

def flipBit (b : Bytes) : Bytes :=
  match b with
  | [] => [1]
  | x :: rest => (x ^^^ 1) :: rest

/-- One subtree's C.1.2 line and the failures of its checks. -/
def inclusionCase (t : Array (Array Bytes)) (start stop index : Nat) : String × List String :=
  let node := nodeOf t
  let proof := subtreeInclusionProof node start stop index
  let entry := sha256 (0x00 :: leafValue index)
  let expected := node start stop
  let bad := mangled proof |>.filterMap fun b =>
    match splitHashes b with
    | none => none
    | some ps =>
      if (evaluateInclusionProof sha256 start stop index entry ps).isSome then
        some s!"mangled inclusion proof for {index} [{start}, {stop}) evaluated"
      else none
  let good := if evaluateInclusionProof sha256 start stop index entry proof == some expected then []
    else [s!"inclusion proof for {index} [{start}, {stop}) did not evaluate to the subtree hash"]
  (hexLine s!"{index} [{start}, {stop})" proof ++ "\n", good ++ bad)

/-- One subtree's C.1.3 line and the failures of its checks. -/
def consistencyCase (t : Array (Array Bytes)) (n start stop : Nat) : String × List String :=
  let node := nodeOf t
  let proof := subtreeConsistencyProof node n start stop
  let sub := node start stop
  let root := node 0 n
  let check (p : List Bytes) (s r : Bytes) := verifyConsistencyProof sha256 n start stop p s r
  let tag := s!"[{start}, {stop}) {n}"
  let bad :=
    (mangled proof |>.filterMap fun b =>
      match splitHashes b with
      | none => none
      | some ps => if check ps sub root then some s!"{tag}: mangled proof verified" else none) ++
    (if check proof (flipBit sub) root then [s!"{tag}: flipped subtree hash verified"] else []) ++
    (if start < stop ∧ check proof sub (flipBit root) then [s!"{tag}: flipped tree hash verified"]
      else [])
  let good := if check proof sub root then [] else [s!"{tag}: proof did not verify"]
  (hexLine tag proof ++ "\n", good ++ bad)

def evalAccumulated (threads : Nat) (fs : Fields) : Except String Outcome := do
  let which ← fs.str "which"
  let max ← fs.nat "max"
  let digest ← fs.hex "digest"
  let t := nodeTable max
  let subtrees := (List.range (max + 1)).flatMap fun stop =>
    (List.range (stop + 1)).filterMap fun start =>
      if validSubtree start stop then some (start, stop) else none
  let cases : Array (String × List String) ← match which with
    | "hashes" =>
      pure (parallelMap threads subtrees.toArray fun (start, stop) =>
        (s!"[{start}, {stop}) {toHex (mth sha256 leafValue start stop)}\n", []))
    | "inclusion" =>
      let items := subtrees.flatMap fun (start, stop) =>
        (List.range (stop - start)).map fun i => (start, stop, start + i)
      pure (parallelMap threads items.toArray fun (start, stop, index) =>
        inclusionCase t start stop index)
    | "consistency" =>
      let items := (List.range (max + 1)).flatMap fun n =>
        subtrees.filterMap fun (start, stop) => if stop ≤ n then some (n, start, stop) else none
      pure (parallelMap threads items.toArray fun (n, start, stop) =>
        consistencyCase t n start stop)
    | "covering" =>
      let items := (List.range (max + 1)).flatMap fun stop =>
        (List.range (stop + 1)).map fun start => (start, stop)
      pure (items.toArray.map fun (start, stop) =>
        let ((ls, le), (rs, re)) := coveringSubtrees start stop
        (s!"[{ls}, {le}) [{rs}, {re})\n", []))
    | w => throw s!"unknown accumulated vector '{w}'"
  let stream := cases.foldl (fun s (line, _) => s.update line.toUTF8) Stream.init
  let got := toHex stream.finish
  let failures := cases.toList.flatMap (·.2)
  let o := judge s!"mtcaccumulated-{which}" (toHex digest) got
  pure (match failures with
    | [] => o
    | f :: _ => { o with failure := some s!"{failures.length} checks failed, first: {f}" })

def evalValid (fs : Fields) : Except String Outcome := do
  let got := toString (validSubtree (← fs.nat "start") (← fs.nat "end"))
  pure (judge "mtcvalid" (← fs.str "result") got)

def evalCover (fs : Fields) : Except String Outcome := do
  let ((ls, le), (rs, re)) := coveringSubtrees (← fs.nat "start") (← fs.nat "end")
  pure (judge "mtccover" s!"{← fs.str "left"} {← fs.str "right"}" s!"{ls}:{le} {rs}:{re}")

/-! ## Lines -/

def evalLine (threads : Nat) (line : String) : Except String (Option Outcome) := do
  let line := line.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then return none
  match line.splitOn " " |>.filter (· ≠ "") with
  | [] => return none
  | kind :: rest =>
    let fs ← parseFields rest
    let simple (k : String) (f : Bytes → Except Error Unit) : Except String Outcome := do
      pure (judge k (← fs.str "result") (verdict (f (← fs.hex "in"))))
    some <$> match kind with
      | "der" => evalDer fs
      | "cert" => simple "cert" fun b => discard (decodeParsed b)
      | "anchor" => simple "anchor" fun b => discard (decodeAnchor b)
      | "spki" => simple "spki" fun b => do discard (PublicKey.decode (← parseAll spki b))
      | "sig" => evalSig fs
      | "selfsigned" => evalSelfSigned fs
      | "path" => evalPath fs
      | "server" => evalServer fs
      | "dnsref" => evalDnsRef fs
      | "dnsconstraint" => evalDnsConstraint fs
      | "ipconstraint" => evalIpConstraint fs
      | "mtcvalid" => evalValid fs
      | "mtccover" => evalCover fs
      | "mtcaccumulated" => evalAccumulated threads fs
      | k => throw s!"unknown kind '{k}'"

end X509.Vectors
