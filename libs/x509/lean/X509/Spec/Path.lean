import X509.Spec.Signature
import X509.Spec.Names
import X509.Spec.Mtc.Certificate

/-!
# Certification path validation (RFC 5280 §6.1) and the TLS server profile

`validatePath` is RFC 5280 §6.1's basic path validation of a prospective path from a trust
anchor, for the inputs §6.1.1 lists, with these choices:

* No certificate policies: the initial policy set is `any-policy`, no explicit policy is
  required and policy mapping isn't inhibited, so §6.1.3 d to f and §6.1.4 a, b, h to j don't
  change the outcome for a path without policy extensions; a critical policy extension is an
  unrecognized critical extension (§6.1.4 o).
* No revocation (§6.1.3 a 3): revocation status is the caller's.
* An issuing certificate is version 3 with `basicConstraints` `cA` TRUE (§6.1.4 k refuses v1 and
  v2 issuers without out-of-band knowledge, which this profile has none of).
* Name constraints are processed for `dNSName`, `iPAddress` and `directoryName`; a name of
  another form under a constraint of that form refuses the certificate (§4.2.1.10).
* A trust anchor may be a Merkle Tree CA (draft-ietf-plants-merkle-tree-certs-09 §7.1): the
  certificate it issues is verified by §7.2 in place of §6.1.3 a 1's signature check, and the
  rest of §6.1 applies unchanged.

`verifyServer` builds a path from the server's certificates to a trust anchor and applies the
TLS 1.3 client's end-entity checks: version 3, not a CA, `digitalSignature`, `id-kp-serverAuth`,
and the reference identifier (RFC 9525).

`Bounds` bounds the work of one verification beyond the path depth and the candidate paths:
decodable intermediates presented, partial chains the search visits, name constraint comparisons
and the attributes of an RDN compared one by one. RFC 5280 sets none of them; `Bounds.rfc5280`
leaves each out, and `Bounds.profile` is the profile's, which `validatePath` and `verifyServer`
apply.
-/

namespace X509.Spec

open Der

/-- RFC 5280 §6.1.1 d's trust anchor information: the trusted CA's name and public key, and the
name constraints RFC 5937 §3 lets a trust anchor carry; for a Merkle Tree CA, its §7.1
configuration. `applied` holds constraints the relying party applies beside the certificate's
own, as Mozilla limits a root its certificate leaves unconstrained; a name must meet both. -/
structure TrustAnchor where
  subject : Name
  spki : Spki
  nameConstraints : Option NameConstraints
  mtc : Option Mtc.MtcCa
  applied : Option NameConstraints := none
  deriving Inhabited

/-- A trust anchor from a certificate the relying party trusts: its subject, public key and
name constraints (RFC 5937 §3); its signature, validity and other extensions are not inputs to
§6.1. -/
def TrustAnchor.ofCertificate (c : Certificate) : Except Error TrustAnchor := do
  let e ← Extensions.decode c.tbs
  pure ⟨c.tbs.subject, c.tbs.spki, e.nameConstraints, none, none⟩

/-- A Merkle Tree CA as a trust anchor (draft-ietf-plants-merkle-tree-certs-09 §7.1): its name
is the CA ID's distinguished name (§5.2, draft-ietf-tls-trust-anchor-ids-08 §4.1), and its
public key is never a working key, since §7.2 verifies what it issues. -/
def TrustAnchor.ofMtcCa (ca : Mtc.MtcCa) : Except Error TrustAnchor := do
  let n ← parseAll name (Mtc.caIdName ca.caId)
  pure ⟨n, default, none, some ca, none⟩

/-! ## Work bounds -/

/-- Bounds on one verification's work, each `none` for RFC 5280's unbounded algorithm:
* `presentedIntermediates`: decodable intermediates a server may present; past it, `pathBudget`.
* `searchNodes`: partial chains the search visits, the end entity's alone the first; past it,
  `pathBudget`.
* `nameConstraintChecks`: comparisons of a name with a subtree, every subtree of every form
  visited counting one, over every candidate path; past it, `nameConstraintBudget`.
* `rdnAttributes`: attributes of one RDN compared one by one (`Rdn.matchesUpTo`). -/
structure Bounds where
  presentedIntermediates : Option Nat
  searchNodes : Option Nat
  nameConstraintChecks : Option Nat
  rdnAttributes : Option Nat

/-- RFC 5280's algorithm, with none of the bounds. -/
def Bounds.rfc5280 : Bounds := ⟨none, none, none, none⟩

/-- The profile's bounds, x509-verify's constants. Sixteen intermediates leave room for every
path of `maxPathIntermediates` and for unused certificates beside it. For 16 intermediates whose
names all issue each other, the search without a node bound visits about 5.8 million partial
chains (16 x 15 x 14 x 13 x 12 x 11); rustls-webpki bounds the same work at 200,000 calls of its
chain builder. 250,000 name constraint comparisons is rustls-webpki's limit; a CA with thousands
of subtrees over a certificate with thousands of names asks for millions. Each attribute of one
RDN is compared with each of the other's, so an RDN of thousands of attributes asks for millions
of comparisons. -/
def Bounds.profile : Bounds := ⟨some 16, some 65536, some 250000, some 16⟩

/-- Name constraint processing with its comparisons counted: the state is the comparisons left,
which an error leaves as they stand, so the count carries over to the next candidate path. -/
abbrev Checked := ExceptT Error (StateM Nat)

/-- A result of the unbounded layer inside `Checked`. -/
def Checked.lift {α : Type} (r : Except Error α) : Checked α := ExceptT.mk (pure r)

/-- One comparison of a name with a subtree, against `b.nameConstraintChecks`. -/
def spendCheck (b : Bounds) : Checked Unit := do
  if b.nameConstraintChecks.isSome then
    let left ← get
    if left = 0 then throw .nameConstraintBudget
    set (left - 1)

/-- A certificate with its extensions decoded. -/
structure Parsed where
  cert : Certificate
  ext : Extensions
  deriving Inhabited

def Parsed.decode (c : Certificate) : Except Error Parsed := do
  pure ⟨c, ← Extensions.decode c.tbs⟩

/-- RFC 5280 §6.1: "A certificate is self-issued if the same DN appears in the subject and issuer
fields". -/
def Parsed.selfIssued (b : Bounds) (p : Parsed) : Bool :=
  p.cert.tbs.subject.matchesUpTo b.rdnAttributes p.cert.tbs.issuer

/-! ## Name constraints state (§6.1.2 b, c; §6.1.4 g) -/

/-- `permitted_subtrees` as the sets of subtrees it is the intersection of, and
`excluded_subtrees` as the union. A name of some form is permitted when every set holding
subtrees of that form has one containing it. -/
structure ConstraintState where
  permitted : List (List GeneralName)
  excluded : List GeneralName
  deriving Inhabited

/-- §6.1.4 g: add a certificate's (or the trust anchor's) constraints. -/
def ConstraintState.add (s : ConstraintState) : Option NameConstraints → ConstraintState
  | none => s
  | some nc => ⟨s.permitted ++ nc.permitted.toList, s.excluded ++ nc.excluded⟩

/-- Whether `n` is within the subtree `base` of the same form, for the forms this profile
processes; `none` for a form it doesn't. -/
def within (b : Bounds) (permittedRole : Bool) (n base : GeneralName) :
    Except Error (Option Bool) :=
  match n, base with
  | .dnsName x, .dnsName b =>
    if !validDnsConstraint b then throw .dnsConstraintMalformed
    -- A presented name this profile can't read is matched conservatively: never permitted,
    -- always excluded.
    else if !validPresentedDns x then pure (some !permittedRole)
    else pure (some (dnsWithin permittedRole x b))
  | .ipAddress x, .ipAddress b => pure (some (ipWithin x b))
  | .directoryName x, .directoryName d => pure (some (x.withinUpTo b.rdnAttributes d))
  | _, _ => pure none

/-- §6.1.3 b and c for one name, each subtree visited counting one comparison. -/
def ConstraintState.check (b : Bounds) (s : ConstraintState) (n : GeneralName) :
    Checked Unit := do
  for set in s.permitted do
    let mut sameForm := false
    let mut found := false
    for base in set do
      spendCheck b
      if base.form = n.form then
        sameForm := true
        match ← Checked.lift (within b true n base) with
        | none => throw .unsupportedNameConstraint
        | some v => found := found || v
    if sameForm && !found then throw .nameNotPermitted
  for base in s.excluded do
    spendCheck b
    if base.form = n.form then
      match ← Checked.lift (within b false n base) with
      | none => throw .unsupportedNameConstraint
      | some true => throw .nameExcluded
      | some false => pure ()

/-- The names §6.1.3 b and c check: the subject name when it isn't empty, and every
`subjectAltName` entry. -/
def Parsed.constrainedNames (p : Parsed) : List GeneralName :=
  (if p.cert.tbs.subject.rdns.isEmpty then [] else [.directoryName p.cert.tbs.subject]) ++
    p.ext.subjectAltName.getD []

/-! ## RFC 5280 §6.1 -/

/-- The working state of §6.1.2. -/
structure State where
  workingKey : Spki
  workingIssuer : Name
  constraints : ConstraintState
  maxPathLength : Nat
  /-- The Merkle Tree CA whose §7.2 verifies the next certificate, in place of `workingKey`. -/
  mtc : Option Mtc.MtcCa
  deriving Inhabited

/-- §6.1.3 a 1, 2 and 4, b and c: basic processing of certificate `i`. `last` is `i = n`. -/
def basicProcessing (b : Bounds) (s : State) (time : DateTime) (last : Bool) (p : Parsed) :
    Checked Unit := do
  let t := p.cert.tbs
  Checked.lift do
    match s.mtc with
    | some ca => Mtc.verifyMtcSignature ca p.cert
    | none =>
      verifySignature (← PublicKey.decode s.workingKey) p.cert.signatureAlgorithm t.encoding
        p.cert.signatureValue
    if time.seconds < t.validity.notBefore.seconds then throw .notYetValid
    if time.seconds > t.validity.notAfter.seconds then throw .expired
    if !t.issuer.matchesUpTo b.rdnAttributes s.workingIssuer then throw .issuerMismatch
  if !p.selfIssued b ∨ last then
    for n in p.constrainedNames do
      s.constraints.check b n

/-- §6.1.4: preparation for the certificate after `i`, with c to g, k to o. -/
def prepareNext (b : Bounds) (s : State) (p : Parsed) : Except Error State := do
  let t := p.cert.tbs
  if t.version ≠ 2 then throw .notCa
  match p.ext.basicConstraints with
  | some bc => if !bc.ca then throw .notCa
  | none => throw .notCa
  let mut maxLen := s.maxPathLength
  if !p.selfIssued b then
    if maxLen = 0 then throw .pathLenExceeded
    maxLen := maxLen - 1
  if let some bc := p.ext.basicConstraints then
    if let some l := bc.pathLen then
      if l < maxLen then maxLen := l
  if let some ku := p.ext.keyUsage then
    if !ku.bit keyUsageKeyCertSign then throw .keyCertSignMissing
  if p.ext.unknownCritical then throw .unknownCriticalExtension
  pure ⟨t.spki, t.subject, s.constraints.add p.ext.nameConstraints, maxLen, none⟩

/-- RFC 5280 §6.1 on a prospective path under `b`, the trust anchor's child first and the end
entity last, at `time`, spending name constraint comparisons from the state. On success, the end
entity has passed §6.1.3 and §6.1.5 f. -/
def validatePathWith (b : Bounds) (anchor : TrustAnchor) (path : List Parsed) (time : DateTime) :
    Checked Unit := do
  let init : State :=
    ⟨anchor.spki, anchor.subject,
      (ConstraintState.add ⟨[], []⟩ anchor.nameConstraints).add anchor.applied, path.length,
      anchor.mtc⟩
  let rec go : State → List Parsed → Checked Unit
    | _, [] => pure ()
    | s, [p] => do
      basicProcessing b s time true p
      if p.ext.unknownCritical then throw .unknownCriticalExtension
    | s, p :: rest => do
      basicProcessing b s time false p
      go (← Checked.lift (prepareNext b s p)) rest
  go init path

/-- `validatePathWith` under `Bounds.profile`, with the whole comparison budget. -/
def validatePath (anchor : TrustAnchor) (path : List Parsed) (time : DateTime) :
    Except Error Unit :=
  let b := Bounds.profile
  ((validatePathWith b anchor path time).run.run' (b.nameConstraintChecks.getD 0))

/-! ## The TLS 1.3 server profile -/

/-- A reference identifier (RFC 9525 §6.1): a DNS domain name or an IP address. -/
inductive ReferenceId where
  | dns (name : Bytes)
  | ip (octets : Bytes)

/-- RFC 9525 §6.3 and §6.4 against the `subjectAltName` entries; the subject's common name is
never an identifier (RFC 9525 §6.3 drops RFC 6125's CN-ID). -/
def matchesReference (sans : List GeneralName) : ReferenceId → Except Error Bool
  | .dns name =>
    match referenceDnsName? name with
    | none => throw .referenceIdentifier
    | some r => pure (sans.any fun | .dnsName p => dnsMatches p r | _ => false)
  | .ip octets =>
    if octets.length ≠ 4 ∧ octets.length ≠ 16 then throw .referenceIdentifier
    else pure (sans.any fun | .ipAddress p => p == octets | _ => false)

/-- The TLS 1.3 client's end-entity checks: a version 3 certificate that isn't a CA
(`basicConstraints` `cA` FALSE or absent), whose `keyUsage`, if present, has `digitalSignature`
for CertificateVerify (RFC 8446 §4.4.2.2), whose `extKeyUsage`, if present, has
`id-kp-serverAuth` (RFC 5280 §4.2.1.12), and with a `subjectAltName` matching the reference
identifier (RFC 9525 §6). -/
def checkEndEntity (p : Parsed) (ref : ReferenceId) : Except Error Unit := do
  if p.cert.tbs.version ≠ 2 then throw .versionNotV3
  if (p.ext.basicConstraints.map (·.ca)).getD false then throw .caUsedAsEndEntity
  if let some ku := p.ext.keyUsage then
    if !ku.bit keyUsageDigitalSignature then throw .digitalSignatureMissing
  if let some eku := p.ext.extKeyUsage then
    if !eku.contains idKpServerAuth then throw .serverAuthMissing
  if !(← matchesReference (p.ext.subjectAltName.getD []) ref) then throw .hostnameMismatch

/-- An issuing certificate's `extKeyUsage`, if present, must also allow `id-kp-serverAuth`
(CA/Browser Forum Baseline Requirements §7.1.2.2, as Chromium, NSS and rustls-webpki chain
it). -/
def checkIssuerEku (p : Parsed) : Except Error Unit := do
  if let some eku := p.ext.extKeyUsage then
    if !eku.contains idKpServerAuth then throw .serverAuthMissing

/-- Intermediates in one path. RFC 5280 sets no limit; six is rustls-webpki's and covers the web
PKI, whose deepest server paths have two or three. -/
def maxPathIntermediates : Nat := 6

/-- Candidate paths tried before giving up: each costs up to `maxPathIntermediates + 1`
signature checks, so this bounds the work a hostile certificate list can ask for. -/
def maxCandidatePaths : Nat := 32

/-- The search's state: candidate paths left, the first refusal met, partial chains visited, name
constraint comparisons left, and whether the search has stopped. It stops when a bound runs out:
with no candidate left no path can validate and the first refusal is already met, so the rest
of the search can't change the result. -/
structure Search where
  budget : Nat
  firstError : Option Error
  nodes : Nat
  checks : Nat
  stopped : Bool
  deriving Inhabited

/-- The search stopped by a bound, noting `pathBudget` unless a refusal came first. -/
def Search.stop (st : Search) : Search :=
  { st with firstError := st.firstError <|> some .pathBudget, stopped := true }

/-- One candidate: validate the path from `anchor` to the end entity and apply the TLS checks.
`chain` is the end entity first. -/
def tryPath (b : Bounds) (anchor : TrustAnchor) (chain : List Parsed) (time : DateTime)
    (ref : ReferenceId) : Checked Unit := do
  let path := chain.reverse
  validatePathWith b anchor path time
  Checked.lift do
    for p in chain.drop 1 do checkIssuerEku p
    match chain with
    | ee :: _ => checkEndEntity ee ref
    | [] => pure ()

/-- Depth-first path building (RFC 4158's search, bounded): from the last certificate of
`chain`, try every trust anchor whose subject matches its issuer, in order, then every unused
intermediate whose subject matches, to depth `maxPathIntermediates`, each counting one node
against `b.searchNodes`. The first valid path wins; otherwise the first refusal met, or
`unknownIssuer` when no candidate path exists. -/
def search (b : Bounds) (anchors : List TrustAnchor) (intermediates : List Parsed)
    (time : DateTime) (ref : ReferenceId) : Nat → List Parsed → Search → Except Search Unit
  | depth, chain, st => do
    let some cur := chain.getLast? | throw st
    let mut st := st
    for a in anchors do
      if a.subject.matchesUpTo b.rdnAttributes cur.cert.tbs.issuer then
        if st.budget = 0 then throw st.stop
        st := { st with budget := st.budget - 1 }
        let (r, left) := (tryPath b a chain time ref).run.run st.checks
        st := { st with checks := left }
        match r with
        | .ok () => return
        | .error e => st := { st with firstError := st.firstError <|> some e }
    match depth with
    | 0 => throw st
    | d + 1 =>
      for i in intermediates do
        if i.cert.tbs.subject.matchesUpTo b.rdnAttributes cur.cert.tbs.issuer ∧
            !(chain.any (·.cert.encoding == i.cert.encoding)) then
          st := { st with nodes := st.nodes + 1 }
          if b.searchNodes.any (st.nodes > ·) then throw st.stop
          match search b anchors intermediates time ref d (chain ++ [i]) st with
          | .ok () => return
          | .error st' => if st'.stopped then throw st' else st := st'
      throw st

/-- Verifies a TLS server's certificate chain (RFC 8446 §4.4.2.2) under `b`: `endEntity` is the
first certificate of the Certificate message and `intermediates` the rest, in any order; the path
is built to one of `anchors` and validated at `time` for the reference identifier `ref`. -/
def verifyServerWith (b : Bounds) (anchors : List TrustAnchor) (endEntity : Bytes)
    (intermediates : List Bytes) (time : DateTime) (ref : ReferenceId) : Except Error Unit := do
  let ee ← Parsed.decode (← Certificate.decode endEntity)
  let mut parsed : List Parsed := []
  for b in intermediates do
    -- A certificate that doesn't decode can't be on a path; it is skipped, as RFC 8446
    -- §4.4.2.2 lets a client ignore certificates it doesn't use.
    match Certificate.decode b >>= Parsed.decode with
    | .ok p => parsed := parsed ++ [p]
    | .error _ => pure ()
  if b.presentedIntermediates.any (parsed.length > ·) then throw .pathBudget
  let init : Search :=
    ⟨maxCandidatePaths, none, 1, b.nameConstraintChecks.getD 0, false⟩
  match search b anchors parsed time ref maxPathIntermediates [ee] init with
  | .ok () => pure ()
  | .error st => throw (st.firstError.getD .unknownIssuer)

/-- `verifyServerWith` under `Bounds.profile`. -/
def verifyServer (anchors : List TrustAnchor) (endEntity : Bytes) (intermediates : List Bytes)
    (time : DateTime) (ref : ReferenceId) : Except Error Unit :=
  verifyServerWith Bounds.profile anchors endEntity intermediates time ref

end X509.Spec
