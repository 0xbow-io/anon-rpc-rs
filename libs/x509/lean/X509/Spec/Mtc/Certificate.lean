import X509.Spec.Mtc.Merkle
import X509.Spec.Signature

/-!
# Merkle Tree Certificates (draft-ietf-plants-merkle-tree-certs-09)

A Merkle Tree Certificate is an X.509 certificate whose signature is an `MTCProof` (§6.2): an
inclusion proof of the certificate's log entry in a subtree of the CA's issuance log, and
cosignatures on that subtree. A relying party verifies it in place of RFC 5280 §6.1.3 a 1's
signature check (§7.2), and the rest of path validation applies unchanged.

Trust anchor IDs (draft-ietf-tls-trust-anchor-ids-08 §4) are relative object identifiers under
`1.3.6.1.4.1`, held here in their binary representation, the contents octets of the RELATIVE-OID
(X.690 §8.20).
-/

namespace X509.Spec.Mtc

open Der X509.Spec

/-- `id-alg-mtcProof` (§6.2): `1.3.6.1.5.5.7.6.67`. -/
def idAlgMtcProof : List Nat := [1, 3, 6, 1, 5, 5, 7, 6, 67]

/-- `id-pe-mtcCertificationAuthority-SHA256` (§5.5): `1.3.6.1.5.5.7.1.38`. -/
def idPeMtcCaSha256 : List Nat := [1, 3, 6, 1, 5, 5, 7, 1, 38]

/-- `id-rdna-trustAnchorID` (draft-ietf-tls-trust-anchor-ids-08 §4.1): `1.3.6.1.5.5.7.25.3`. -/
def idRdnaTrustAnchorId : List Nat := [1, 3, 6, 1, 5, 5, 7, 25, 3]

/-- `HASH` for `id-pe-mtcCertificationAuthority-SHA256`: SHA-256, `HASH_SIZE` 32 (§5). -/
def hash : Bytes → Bytes := sha256
def hashSize : Nat := 32

/-- The longest trust anchor ID binary representation (draft-ietf-tls-trust-anchor-ids-08 §4:
"MUST NOT exceed 32 bytes"). -/
def maxTrustAnchorIdOctets : Nat := 32

/-! ## Trust anchor IDs -/

/-- A trust anchor ID's arcs, from its binary representation; `none` for one that is empty,
longer than 32 octets, or not RELATIVE-OID contents within `Der.maxArcBits` (§5.3.1 lets an
implementation bound OID components and fail on a larger one). -/
def trustAnchorArcs (id : Bytes) : Option (List Nat) :=
  if id.length > maxTrustAnchorIdOctets then none
  else match decodeRelativeOid id with
    | .ok arcs => some arcs
    | .error _ => none

/-- The binary representation of a trust anchor ID from its arcs (X.690 §8.20.2). -/
def trustAnchorId (arcs : List Nat) : Bytes := arcs.flatMap encodeSubidentifier

/-- A string's ASCII octets. -/
def ascii (s : String) : Bytes := s.toList.map fun (c : Char) => UInt8.ofNat c.toNat

/-- The decimal representation of a non-negative integer (§2). -/
def decimal (n : Nat) : Bytes := ascii (toString n)

/-- §5.3.1: `cosigner_name` and `log_origin` are the ASCII string `oid/1.3.6.1.4.1.` followed by
the trust anchor ID's ASCII (dotted decimal) representation. -/
def originName (arcs : List Nat) : Bytes :=
  ascii "oid/1.3.6.1.4.1." ++ ((arcs.map decimal).intersperse [0x2e]).flatten

/-- The distinguished name of a trust anchor ID (draft-ietf-tls-trust-anchor-ids-08 §4.1): one
RDN of one attribute, `id-rdna-trustAnchorID`, whose value is the RELATIVE-OID. -/
def caIdName (id : Bytes) : Bytes :=
  let atv := encodeTlv tagSequence (encodeTlv tagOid (encodeOidContents idRdnaTrustAnchorId) ++
    encodeTlv tagRelativeOid id)
  encodeTlv tagSequence (encodeTlv tagSet atv)

/-- The trust anchor ID that a name of `caIdName`'s form carries. -/
def caIdOfName (n : Name) : Option Bytes :=
  match n.rdns with
  | [[a]] =>
    match a.value with
    | .relativeOid _ =>
      if a.type = idRdnaTrustAnchorId then
        match readTlv a.valueEncoding with
        | .ok (tlv, _) => some tlv.contents
        | .error _ => none
      else none
    | _ => none
  | _ => none

/-! ## MTCProof (§6.2), in the TLS presentation language (RFC 9846 §3) -/

/-- Reads a `uintN` of `n` octets, big-endian. -/
def readUint (n : Nat) (b : Bytes) : Option (Nat × Bytes) :=
  if b.length < n then none else some (octetsToNat (b.take n), b.drop n)

/-- Reads an `opaque v<lo..hi>` with an `n`-octet length prefix. -/
def readVector (n lo hi : Nat) (b : Bytes) : Option (Bytes × Bytes) := do
  let (len, rest) ← readUint n b
  if len < lo ∨ len > hi ∨ rest.length < len then none else some (rest.take len, rest.drop len)

/-- Items of a vector's contents, each read by `f`; each item consumes at least one octet, so
`fuel` (the contents' length) bounds the loop. -/
def readItems {α : Type} (f : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b => do
    let (a, rest) ← f b
    if rest.length ≥ b.length then none
    let as ← readItems f fuel rest
    pure (a :: as)

/-- `Cosignature { TrustAnchorID cosigner_id; opaque signature<0..2^16-1>; }` with
`TrustAnchorID<1..2^8-1>`. -/
structure Cosignature where
  cosignerId : Bytes
  signature : Bytes
  deriving Inhabited

def readCosignature (b : Bytes) : Option (Cosignature × Bytes) := do
  let (id, rest) ← readVector 1 1 255 b
  let (sig, rest) ← readVector 2 0 65535 rest
  pure (⟨id, sig⟩, rest)

/-- `MTCProof`. `extensions` keeps its encoding with the length prefix, which is also how the
`MTCLogEntry` carries it (§5.2.1). -/
structure MtcProof where
  extensions : Bytes
  start : Nat
  stop : Nat
  inclusionProof : Bytes
  signatures : List Cosignature
  deriving Inhabited

/-- §6.2's cosigner ID order: shorter first, then lexicographic. -/
def idBefore (a b : Bytes) : Bool :=
  a.length < b.length ∨ (a.length = b.length ∧ decide (a.map (·.toNat) < b.map (·.toNat)))

/-- Each cosigner ID strictly after the one before (§6.2: "MUST reject the input if there are
duplicate cosigner_id values, or if they are not ordered correctly"). -/
def strictlyOrdered : List Bytes → Bool
  | a :: b :: rest => idBefore a b ∧ strictlyOrdered (b :: rest)
  | _ => true

/-- Decodes the `signatureValue` octets as exactly one `MTCProof` (§6.2, §7.2 step 2). The
extension list's items are `MTCLogEntryExtension { uint16 extension_type; opaque
extension_data<0..2^16-1>; }` (§5.2.1). -/
def MtcProof.decode (b : Bytes) : Option MtcProof := do
  let (ext, rest) ← readVector 2 0 65535 b
  discard <| readItems (fun x => do
    let (_, r) ← readUint 2 x
    readVector 2 0 65535 r) ext.length ext
  let (start, rest) ← readUint 6 rest
  let (stop, rest) ← readUint 6 rest
  let (proof, rest) ← readVector 2 0 65535 rest
  let (sigs, rest) ← readVector 3 0 (2 ^ 24 - 1) rest
  if !rest.isEmpty then none
  let signatures ← readItems readCosignature sigs.length sigs
  if !strictlyOrdered (signatures.map (·.cosignerId)) then none
  pure ⟨b.take (2 + ext.length), start, stop, proof, signatures⟩

/-! ## Log entries (§5.2.1) and cosigned subtrees (§5.3.1) -/

/-- `tbs_cert_entry` (§5.2.1). -/
def tbsCertEntry : Nat := 1

/-- §7.2 steps 7 and 8: the `MTCLogEntry` of a certificate: the proof's `extensions`, type
`tbs_cert_entry`, and `tbs_cert_entry_data`, the DER fields of the `TBSCertificateLogEntry`
concatenated: `version`, `issuer`, `validity`, `subject`, `subjectPublicKeyAlgorithm` (the
`subjectPublicKeyInfo`'s algorithm), `subjectPublicKeyInfoHash` (an OCTET STRING of the hash of
the `subjectPublicKeyInfo`'s DER encoding) and the unique identifiers and extensions as the
TBSCertificate has them. -/
def logEntry (t : TbsCertificate) (extensions : Bytes) : Bytes :=
  extensions ++ natToOctets tbsCertEntry 2 ++ t.versionEncoding ++ t.issuer.encoding ++
    t.validity.encoding ++ t.subject.encoding ++ t.spki.algorithm.encoding ++
    encodeTlv tagOctetString (hash t.spki.encoding) ++ t.afterSpki

/-- `CosignedSubtree` (§5.3.1) with timestamp zero, as §7.2 step 12 builds it:
`"subtree/v1\n\0"`, `cosigner_name<1..2^8-1>`, `uint64 timestamp`, `log_origin<1..2^8-1>`,
`uint64 start`, `uint64 end`, `subtree_hash`. -/
def cosignedSubtree (cosignerName logOrigin : Bytes) (start stop : Nat) (subtreeHash : Bytes) :
    Bytes :=
  ascii "subtree/v1\n" ++ [0] ++
    (UInt8.ofNat cosignerName.length :: cosignerName) ++ natToOctets 0 8 ++
    (UInt8.ofNat logOrigin.length :: logOrigin) ++ natToOctets start 8 ++ natToOctets stop 8 ++
    subtreeHash

/-! ## Relying party configuration (§7.1) -/

/-- A cosigner the relying party knows: its ID, public key and signature algorithm (§5.3, §7.1). -/
structure Cosigner where
  id : Bytes
  key : Spki
  algorithm : AlgorithmIdentifier
  deriving Inhabited

/-- A trusted subtree (§7.4): log number, interval and hash. -/
structure TrustedSubtree where
  logNumber : Nat
  start : Nat
  stop : Nat
  hash : Bytes
  deriving Inhabited

/-- The cosigner requirement (§7.3): every `required` cosigner, and at least `quorum` of
`quorumOf`, with a valid signature. -/
structure CosignerPolicy where
  required : List Bytes
  quorum : Nat
  quorumOf : List Bytes
  deriving Inhabited

/-- A Merkle Tree CA as a relying party is configured with it (§7.1). -/
structure MtcCa where
  caId : Bytes
  cosigners : List Cosigner
  policy : CosignerPolicy
  trustedSubtrees : List TrustedSubtree
  /-- Revoked serial number ranges, half-open (§7.5). -/
  revoked : List (Nat × Nat)
  deriving Inhabited

/-- The CA a CA certificate describes (§5.5, §7.1): the CA ID from the subject, the CA cosigner
from the subject public key and the critical `MTCCertificationAuthority` extension's `sigAlg`, a
policy requiring that cosigner (§7.3's authenticity), no trusted subtrees, and the revoked
ranges `[0, minSerial)` and `[maxSerial + 1, 2^64)`. Further cosigners, a quorum and trusted
subtrees come from out-of-band information. -/
def MtcCa.ofCertificate (c : Certificate) : Except Error MtcCa := do
  let t := c.tbs
  let some caId := caIdOfName t.subject | throw .mtcIssuer
  let some e := t.extension? idPeMtcCaSha256 | throw .mtcIssuer
  if !e.critical then throw .mtcIssuer
  let (sigAlg, minSerial, maxSerial) ← parseAll (do
    let s ← element tagSequence
    StateT.lift <| parseAll (do pure (← algorithmIdentifier, ← integer, ← integer)) s.contents)
    e.value
  let lo : Int := 2 ^ 48
  let hi : Int := 2 ^ 64 - 1
  if minSerial < lo ∨ minSerial > hi ∨ maxSerial < lo ∨ maxSerial > hi then throw .mtcIssuer
  pure ⟨caId, [⟨caId, t.spki, sigAlg⟩], ⟨[caId], 0, []⟩, [],
    [(0, minSerial.toNat), (maxSerial.toNat + 1, 2 ^ 64)]⟩

/-! ## Verification (§7.2) -/

/-- Whether the cosignatures with valid signatures satisfy the policy (§7.3). -/
def CosignerPolicy.satisfied (p : CosignerPolicy) (valid : List Bytes) : Bool :=
  p.required.all valid.contains ∧ (p.quorumOf.filter valid.contains).length ≥ p.quorum

/-- The proof's hashes: `inclusion_proof` is the hashes concatenated (§6.2); a length that isn't
a multiple of `HASH_SIZE` is no proof. -/
def splitHashes (b : Bytes) : Option (List Bytes) :=
  if b.length % hashSize ≠ 0 then none
  else some ((List.range (b.length / hashSize)).map fun i => (b.drop (hashSize * i)).take hashSize)

/-- §7.2 Verifying Certificate Signatures, for a certificate whose issuer is the Merkle Tree CA
`ca`:
1. `signature` is `id-alg-mtcProof` with parameters omitted (`Certificate.decode` already made
   `signatureAlgorithm` equal to it);
2. `signatureValue` is one `MTCProof`, whole octets with nothing after it;
3. the serial number is in `[0, 2^64)`;
4. not in a revoked range;
5. `index` is its low 48 bits and `log_number` the rest, which isn't zero;
6. `log_id` is the CA ID, then 0, then `log_number` (§5.2);
7 to 9. `entry_hash = HASH(0x00 ‖ MTCLogEntry)`;
10. the inclusion proof evaluates to `expected_subtree_hash` (§4.3.2);
11. if a trusted subtree has this log number, start and end, its hash must be the expected one;
12. otherwise the valid cosignatures from configured cosigners, each over the `CosignedSubtree`
   for this subtree, must satisfy the policy; unrecognized cosigners are ignored. -/
def verifyMtcSignature (ca : MtcCa) (c : Certificate) : Except Error Unit := do
  let t := c.tbs
  if t.signature.algorithm ≠ idAlgMtcProof ∨ t.signature.parameters.isSome then
    throw .mtcAlgorithm
  let some proofOctets := c.signatureValue.octets? | throw .mtcProofEncoding
  let some proof := MtcProof.decode proofOctets | throw .mtcProofEncoding
  if t.serial < 0 ∨ t.serial ≥ 2 ^ 64 then throw .mtcSerial
  let serial := t.serial.toNat
  if ca.revoked.any fun (lo, hi) => lo ≤ serial ∧ serial < hi then throw .mtcRevoked
  let index := serial % 2 ^ 48
  let logNumber := serial / 2 ^ 48
  if logNumber = 0 then throw .mtcSerial
  let some caArcs := trustAnchorArcs ca.caId | throw .mtcIssuer
  if caIdOfName t.issuer ≠ some ca.caId then throw .mtcIssuer
  let logArcs := caArcs ++ [0, logNumber]
  let entry := logEntry t proof.extensions
  if entry.length > 65535 then throw .mtcEntryTooLarge
  let entryHash := hash (0x00 :: entry)
  let some hashes := splitHashes proof.inclusionProof | throw .mtcInclusionProof
  let some expected := evaluateInclusionProof hash proof.start proof.stop index entryHash hashes
    | throw .mtcInclusionProof
  match ca.trustedSubtrees.find? fun s =>
      s.logNumber = logNumber ∧ s.start = proof.start ∧ s.stop = proof.stop with
  | some s => if s.hash ≠ expected then throw .mtcSubtreeHash
  | none =>
    let valid := proof.signatures.filterMap fun sig =>
      match ca.cosigners.find? (·.id == sig.cosignerId), trustAnchorArcs sig.cosignerId with
      | some co, some coArcs =>
        let msg := cosignedSubtree (originName coArcs) (originName logArcs) proof.start proof.stop
          expected
        let ok := match PublicKey.decode co.key with
          | .ok key => (verifySignature key co.algorithm msg ⟨0, sig.signature⟩).toBool
          | .error _ => false
        if ok then some sig.cosignerId else none
      | _, _ => none
    if !ca.policy.satisfied valid then throw .mtcCosigners

end X509.Spec.Mtc
