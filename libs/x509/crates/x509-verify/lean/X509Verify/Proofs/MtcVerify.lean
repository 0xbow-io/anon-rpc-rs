import X509Verify.Proofs.LogEntry
import X509Verify.Proofs.CosignedSubtree

/-!
# Merkle Tree Certificate signatures (draft-ietf-plants-merkle-tree-certs-09 §7.2)

The specification collects the IDs of the cosigners with a valid signature and then asks the
policy. The verifier checks a signature only for a cosigner the policy names. Cosigner IDs in a
proof are distinct, so both look at the same signature for an ID.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

/-! ## The specification's steps -/

/-- §7.2 steps 1 and 2. -/
def proofOf (c : Certificate) : Except X509.Spec.Error X509.Spec.Mtc.MtcProof :=
  if c.tbs.signature.algorithm ≠ idAlgMtcProof ∨ c.tbs.signature.parameters.isSome then
    .error .mtcAlgorithm
  else match c.signatureValue.octets? with
    | none => .error .mtcProofEncoding
    | some octets => match X509.Spec.Mtc.MtcProof.decode octets with
      | none => .error .mtcProofEncoding
      | some proof => .ok proof

/-- §7.2 steps 3 to 5: the log number and the index. -/
def logPosition (ca : X509.Spec.Mtc.MtcCa) (serial : Int) : Except X509.Spec.Error (Nat × Nat) :=
  if serial < 0 ∨ serial ≥ 2 ^ 64 then .error .mtcSerial
  else if ca.revoked.any fun (lo, hi) => lo ≤ serial.toNat ∧ serial.toNat < hi then .error .mtcRevoked
  else if serial.toNat / 2 ^ 48 = 0 then .error .mtcSerial
  else .ok (serial.toNat / 2 ^ 48, serial.toNat % 2 ^ 48)

/-- §7.2 steps 6 to 10: the CA's arcs and the hash of the subtree. -/
def subtreeHash (ca : X509.Spec.Mtc.MtcCa) (t : TbsCertificate) (proof : X509.Spec.Mtc.MtcProof)
    (index : Nat) : Except X509.Spec.Error (List Nat × Bytes) :=
  match trustAnchorArcs ca.caId with
  | none => .error .mtcIssuer
  | some caArcs =>
    if caIdOfName t.issuer ≠ some ca.caId then .error .mtcIssuer
    else if (logEntry t proof.extensions).length > 65535 then .error .mtcEntryTooLarge
    else match (splitHashes proof.inclusionProof).bind fun hs =>
        evaluateInclusionProof Mtc.hash proof.start proof.stop index
          (Mtc.hash (0x00 :: logEntry t proof.extensions)) hs with
      | none => .error .mtcInclusionProof
      | some expected => .ok (caArcs, expected)

/-- Whether a cosignature is from a configured cosigner and valid over the subtree. -/
def validCosignature (ca : X509.Spec.Mtc.MtcCa) (logArcs : List Nat) (start stop : Nat)
    (expected : Bytes) (sig : X509.Spec.Mtc.Cosignature) : Bool :=
  match ca.cosigners.find? (·.id == sig.cosignerId), trustAnchorArcs sig.cosignerId with
  | some co, some coArcs =>
    match PublicKey.decode co.key with
    | .ok key => (verifySignature key co.algorithm (cosignedSubtree (originName coArcs)
        (originName logArcs) start stop expected) ⟨0, sig.signature⟩).toBool
    | .error _ => false
  | _, _ => false

/-- §7.2 steps 11 and 12. -/
def checkSubtree (ca : X509.Spec.Mtc.MtcCa) (proof : X509.Spec.Mtc.MtcProof) (caArcs : List Nat)
    (logNumber : Nat) (expected : Bytes) : Except X509.Spec.Error Unit :=
  match ca.trustedSubtrees.find? fun s =>
      s.logNumber = logNumber ∧ s.start = proof.start ∧ s.stop = proof.stop with
  | some s => if s.hash ≠ expected then .error .mtcSubtreeHash else .ok ()
  | none =>
    if ca.policy.satisfied ((proof.signatures.filter (validCosignature ca (caArcs ++ [0, logNumber])
      proof.start proof.stop expected)).map (·.cosignerId)) then .ok () else .error .mtcCosigners

theorem verifyMtcSignature_eq (ca : X509.Spec.Mtc.MtcCa) (c : Certificate) :
    verifyMtcSignature ca c = (proofOf c >>= fun proof => logPosition ca c.tbs.serial >>= fun p =>
      subtreeHash ca c.tbs proof p.2 >>= fun h => checkSubtree ca proof h.1 p.1 h.2) := by
  unfold verifyMtcSignature proofOf
  by_cases h1 : c.tbs.signature.algorithm ≠ idAlgMtcProof ∨ c.tbs.signature.parameters.isSome = true
  · simp only [ite_eq_left h1]; rfl
  simp only [ite_eq_right h1]
  cases c.signatureValue.octets? with
  | none => rfl
  | some octets =>
  simp only
  cases X509.Spec.Mtc.MtcProof.decode octets with
  | none => rfl
  | some proof =>
  simp only [cert_bind_ok]
  unfold logPosition
  by_cases h2 : c.tbs.serial < 0 ∨ c.tbs.serial ≥ 2 ^ 64
  · simp only [ite_eq_left h2]; rfl
  simp only [ite_eq_right h2]
  by_cases h3 : (ca.revoked.any fun (lo, hi) => lo ≤ c.tbs.serial.toNat ∧ c.tbs.serial.toNat < hi) = true
  · simp only [ite_eq_left h3]; rfl
  simp only [ite_eq_right h3]
  by_cases h4 : c.tbs.serial.toNat / 2 ^ 48 = 0
  · simp only [ite_eq_left h4]; rfl
  simp only [ite_eq_right h4, cert_bind_ok]
  unfold subtreeHash
  cases trustAnchorArcs ca.caId with
  | none => rfl
  | some caArcs =>
  simp only
  by_cases h5 : caIdOfName c.tbs.issuer ≠ some ca.caId
  · simp only [ite_eq_left h5]; rfl
  simp only [ite_eq_right h5]
  by_cases h6 : (logEntry c.tbs proof.extensions).length > 65535
  · simp only [ite_eq_left h6]; rfl
  simp only [ite_eq_right h6]
  cases splitHashes proof.inclusionProof with
  | none => rfl
  | some hs =>
  simp only [Option.bind_some]
  cases evaluateInclusionProof Mtc.hash proof.start proof.stop (c.tbs.serial.toNat % 2 ^ 48)
    (Mtc.hash (0x00 :: logEntry c.tbs proof.extensions)) hs with
  | none => rfl
  | some expected =>
  simp only [cert_bind_ok]
  unfold checkSubtree
  cases ca.trustedSubtrees.find? fun s => decide (s.logNumber = c.tbs.serial.toNat / 2 ^ 48 ∧
      s.start = proof.start ∧ s.stop = proof.stop) with
  | some s =>
    simp only
    by_cases h7 : s.hash ≠ expected
    · simp only [ite_eq_left h7]; rfl
    · simp only [ite_eq_right h7]; rfl
  | none =>
    simp only
    generalize hv : validCosignature ca (caArcs ++ [0, c.tbs.serial.toNat / 2 ^ 48]) proof.start
      proof.stop expected = valid
    have key : ∀ g : X509.Spec.Mtc.Cosignature → Option Bytes,
        (∀ s, g s = if valid s then some s.cosignerId else none) →
        (if (!ca.policy.satisfied (proof.signatures.filterMap g)) = true then
          (throw .mtcCosigners : Except X509.Spec.Error Unit) else pure ()) =
        if ca.policy.satisfied ((proof.signatures.filter valid).map (·.cosignerId)) then .ok ()
          else .error .mtcCosigners := by
      intro g hg
      have : proof.signatures.filterMap g = (proof.signatures.filter valid).map (·.cosignerId) := by
        rw [show g = fun s => if valid s then some s.cosignerId else none from funext hg]
        induction proof.signatures with
        | nil => rfl
        | cons a l ih =>
          rw [List.filterMap_cons, List.filter_cons, ih]
          cases valid a <;> simp
      rw [this]
      cases ca.policy.satisfied ((proof.signatures.filter valid).map (·.cosignerId)) <;> rfl
    refine key _ ?_
    intro sig
    rw [← hv]
    unfold validCosignature
    cases ca.cosigners.find? (·.id == sig.cosignerId) with
    | none => rfl
    | some co =>
      cases trustAnchorArcs sig.cosignerId with
      | none => rfl
      | some coArcs => rfl

/-! ## Distinct cosigner IDs -/

theorem idBefore_iff (a b : Bytes) : idBefore a b = true ↔ a.length < b.length ∨
    (a.length = b.length ∧ a.map (·.toNat) < b.map (·.toNat)) := by
  unfold idBefore; simp

theorem idBefore_trans {a b c : Bytes} (h1 : idBefore a b = true) (h2 : idBefore b c = true) :
    idBefore a c = true := by
  rw [idBefore_iff] at h1 h2 ⊢
  rcases h1 with h1 | ⟨h1, l1⟩ <;> rcases h2 with h2 | ⟨h2, l2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, List.lt_trans l1 l2⟩

theorem idBefore_ne {a b : Bytes} (h : idBefore a b = true) : a ≠ b := by
  rintro rfl
  rw [idBefore_iff] at h
  rcases h with h | ⟨-, h⟩
  · omega
  · exact List.lt_irrefl _ h

theorem ordered_distinct : ∀ {l : List Bytes}, strictlyOrdered l = true →
    l.Pairwise fun a b => idBefore a b = true
  | [], _ => .nil
  | [a], _ => by simp
  | a :: b :: l, h => by
    simp only [strictlyOrdered, Bool.decide_and, Bool.decide_eq_true, Bool.and_eq_true] at h
    have ih := ordered_distinct h.2
    refine .cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact idBefore_trans h.1 ((List.pairwise_cons.mp ih).1 c hc)

/-- An ID has a valid cosignature exactly when the first cosignature with that ID is valid. -/
theorem valid_contains (valid : X509.Spec.Mtc.Cosignature → Bool) (id : Bytes) :
    ∀ {l : List X509.Spec.Mtc.Cosignature}, strictlyOrdered (l.map (·.cosignerId)) = true →
    ((l.filter valid).map (·.cosignerId)).contains id =
      (l.find? (fun c => c.cosignerId == id)).any valid := by
  intro l h
  have hp := List.pairwise_map.mp (ordered_distinct h)
  clear h
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    have ih := ih h2
    rw [List.find?_cons, List.filter_cons]
    by_cases ha : a.cosignerId = id
    · have hno : ((l.filter valid).map (·.cosignerId)).contains id = false := by
        rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
        rintro ⟨c, hc, he⟩
        exact idBefore_ne (h1 c (List.mem_of_mem_filter hc)) (ha.trans he.symm)
      rw [show (a.cosignerId == id) = true by simpa using ha]
      cases hv : valid a with
      | true => simp [ha, hv]
      | false => simp only [Bool.false_eq_true, ite_false, Option.any_some, hv]; exact hno
    · rw [show (a.cosignerId == id) = false by simpa using ha]
      simp only
      rw [← ih]
      have hne : (id == a.cosignerId) = false := by simpa using fun h => ha h.symm
      cases valid a with
      | true => simp only [ite_true, List.map_cons, List.contains_cons, hne, Bool.false_or]
      | false => simp only [Bool.false_eq_true, ite_false]

/-! ## The steps -/

theorem alg_mtc_proof : decodeOid (bytes mtc.ID_ALG_MTC_PROOF.val) = .ok idAlgMtcProof := by
  oid_const mtc.ID_ALG_MTC_PROOF [43, 6, 1, 5, 5, 7, 6, 67]

theorem proof_of_spec (c : cert.Certificate) (h : CertOk c) :
    mtc.proof_of c ⦃ x => Match (fun p q => ProofRel p q ∧
      p.extensions.length + 17 ≤ c.signature_value.bytes.length) x (proofOf (certOf c)) ⦄ := by
  unfold mtc.proof_of proofOf
  rw [is_spec h.tbs.signature alg_mtc_proof, bind_ok]
  have e1 : (certOf c).tbs.signature.algorithm = arcs c.tbs.signature.algorithm := rfl
  have e2 : (certOf c).tbs.signature.parameters.isSome = c.tbs.signature.parameters.isSome := by
    simp [certOf, tbsOf, algOf]
  have e3 : (certOf c).signatureValue = bitsOf c.signature_value := rfl
  rw [e1, e2, e3]
  by_cases ha : arcs c.tbs.signature.algorithm = idAlgMtcProof
  swap
  · rw [ite_eq_right (by simpa using ha), ite_eq_left (Or.inl ha)]
    simp [errE]
  rw [ite_eq_left (by simpa using ha)]
  cases hpar : c.tbs.signature.parameters with
  | some e =>
    rw [ite_eq_left (show arcs c.tbs.signature.algorithm ≠ idAlgMtcProof ∨
      (some e).isSome = true from Or.inr rfl)]
    simp [core.option.Option.is_some, errE]
  | none =>
  rw [ite_eq_right (show ¬(arcs c.tbs.signature.algorithm ≠ idAlgMtcProof ∨
    (none : Option reader.Element).isSome = true) by simp [ha])]
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (octets_bits c.signature_value) ?_
  rintro o ⟨ho, hb⟩
  rw [← ho]
  cases o with
  | none => simp [errE]
  | some s =>
  simp only [Option.map_some]
  refine WP.spec_bind (mtc_proof_decode_spec s) ?_
  intro r hr
  cases hd : X509.Spec.Mtc.MtcProof.decode (bytes s.val) with
  | none =>
    rw [hd] at hr
    cases r with
    | some _ => exact hr.elim
    | none => simp [errE]
  | some q =>
    rw [hd] at hr
    cases r with
    | none => exact hr.elim
    | some p =>
      simp only [WP.spec_ok, match_ok_ok]
      rw [← hb s rfl]
      exact hr

theorem log_position_spec (ca : mtc.MtcCa) (serial : Slice Std.U8) (i : Int)
    (h : decodeInteger (bytes serial.val) = .ok i) :
    mtc.log_position ca serial ⦃ x => Match (fun a b => b = (a.1.val, a.2.val)) x
      (logPosition (caOf ca) i) ⦄ := by
  unfold mtc.log_position logPosition
  refine WP.spec_bind (serial_number_spec serial i h) ?_
  intro o ho
  by_cases hi : 0 ≤ i ∧ i < 2 ^ 64
  swap
  · rw [ite_eq_right hi] at ho
    subst ho
    rw [ite_eq_left (by omega)]
    simp [errE]
  rw [ite_eq_left hi] at ho
  obtain ⟨u, rfl, hu⟩ := ho
  have hn : i.toNat = u.val := by omega
  rw [ite_eq_right (by omega), hn]
  simp only
  refine WP.spec_bind (revoked_spec ca u) ?_
  rintro b rfl
  cases hr : (caOf ca).revoked.any fun (lo, hi) => lo ≤ u.val ∧ u.val < hi with
  | true => simp [errE]
  | false =>
  simp only [Bool.false_eq_true, ite_false]
  step as ⟨l, hl⟩
  have hl' : l.val = u.val / 2 ^ 48 := by rw [hl, Nat.shiftRight_eq_div_pow]
  by_cases h0 : u.val / 2 ^ 48 = 0
  · rw [ite_eq_left h0, ite_eq_left (show l = 0#u64 from UScalar.eq_of_val_eq (by rw [hl', h0]; rfl))]
    simp [errE]
  rw [ite_eq_right h0, ite_eq_right (show ¬l = 0#u64 from fun e => h0 (by rw [← hl', e]; rfl))]
  refine WP.spec_bind shl_48 ?_
  intro m hm
  step as ⟨k, hk⟩
  have hkv : k.val = 2 ^ 48 - 1 := by rw [hk, hm]
  simp only [lift, bind_ok, WP.spec_ok, match_ok_ok, Prod.mk.injEq]
  refine ⟨hl'.symm, ?_⟩
  rw [UScalar.val_and, hkv, Nat.and_two_pow_sub_one_eq_mod]

theorem subtree_hash_spec (ca : mtc.MtcCa) (c : cert.Certificate) (h : CertOk c)
    {p : mtc.MtcProof} {q : X509.Spec.Mtc.MtcProof} (hp : ProofRel p q)
    (hfit : p.extensions.length + 17 ≤ c.signature_value.bytes.length) (index : Std.U64) :
    mtc.subtree_hash ca c.tbs p index ⦃ x => Match (fun a b => b.2 = bytes a.val ∧
        trustAnchorArcs (caOf ca).caId = some b.1) x
      (subtreeHash (caOf ca) (certOf c).tbs q index.val) ⦄ := by
  unfold mtc.subtree_hash subtreeHash
  refine WP.spec_bind (valid_trust_anchor_id_spec ca.ca_id) ?_
  rintro b rfl
  have e0 : (caOf ca).caId = bytes ca.ca_id.val := rfl
  rw [e0]
  cases ha : trustAnchorArcs (bytes ca.ca_id.val) with
  | none => simp [errE]
  | some caArcs =>
  simp only [Option.isSome_some, ite_true]
  unfold mtc.issued_by der.same_octets
  have hissuer : (do
      let o ← mtc.ca_id_of_name c.tbs.issuer
      match o with
      | none => ok false
      | some id => core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 id ca.ca_id) ⦃ b =>
        b = decide (caIdOfName (nameOf c.tbs.issuer) = some (bytes ca.ca_id.val)) ⦄ := by
    refine WP.spec_bind (ca_id_of_name_spec _ h.tbs.issuer) ?_
    intro o ho
    rw [← ho]
    cases o with
    | none => simp
    | some id => simp [slice_eq_spec]
  refine WP.spec_bind hissuer ?_
  rintro b rfl
  rw [show (certOf c).tbs.issuer = nameOf c.tbs.issuer from rfl]
  by_cases hid : caIdOfName (nameOf c.tbs.issuer) = some (bytes ca.ca_id.val)
  swap
  · rw [ite_eq_right (by simpa using hid), ite_eq_left hid]
    simp [errE]
  rw [ite_eq_left (by simpa using hid), ite_eq_right (by simpa using hid)]
  have hentry := h.entry
  refine WP.spec_bind (entry_hash_spec c.tbs p.extensions (by omega)) ?_
  rw [hp.extensions, show (certOf c).tbs = tbsOf c.tbs from rfl]
  intro r hr
  by_cases hbig : (logEntry (tbsOf c.tbs) q.extensions).length > 65535
  · rw [ite_eq_left hbig] at hr ⊢
    subst hr
    refused
    simp [errE]
  rw [ite_eq_right hbig] at hr ⊢
  obtain ⟨a, rfl, hah⟩ := hr
  accepted
  refine WP.spec_bind (evaluate_inclusion_proof_spec p.start p.«end» index a p.inclusion_proof) ?_
  rw [hp.inclusion, hp.start, hp.stop, hah]
  intro o ho
  rw [← ho]
  cases o with
  | none => simp [errE]
  | some a => simp

/-! ## The cosignatures -/

/-- What the checks of one proof's cosignatures share. -/
structure CosignedOk {V : Type} (inst : signature.Verifier V) (s : mtc.CosignedBy V)
    (q : X509.Spec.Mtc.MtcProof) (caArcs : List Nat) : Prop where
  sound : Sound inst s.verifier
  ca : CaOk s.ca
  proof : ProofRel s.proof q
  arcs : trustAnchorArcs (bytes s.ca.ca_id.val) = some caArcs

/-- The specification's check of one cosignature, for the subtree of `s`. -/
def validFor {V : Type} (s : mtc.CosignedBy V) (q : X509.Spec.Mtc.MtcProof) (caArcs : List Nat) :
    X509.Spec.Mtc.Cosignature → Bool :=
  validCosignature (caOf s.ca) (caArcs ++ [0, s.log_number.val]) q.start q.stop
    (bytes s.expected.val)

/-- The IDs the specification finds valid. -/
def validIds {V : Type} (s : mtc.CosignedBy V) (q : X509.Spec.Mtc.MtcProof) (caArcs : List Nat) :
    List Bytes := (q.signatures.filter (validFor s q caArcs)).map (·.cosignerId)

theorem cosigned_spec {V : Type} {inst : signature.Verifier V} {s : mtc.CosignedBy V}
    {q : X509.Spec.Mtc.MtcProof} {caArcs : List Nat} (h : CosignedOk inst s q caArcs)
    (id : Slice Std.U8) :
    mtc.CosignedBy.cosigned inst s id ⦃ b => b = (validIds s q caArcs).contains (bytes id.val) ⦄ := by
  unfold validIds
  rw [valid_contains _ _ h.proof.ordered]
  unfold mtc.CosignedBy.cosigned
  refine WP.spec_bind (signature_of_spec h.proof id) ?_
  rintro o ⟨ho, hlen⟩
  cases hf : q.signatures.find? (fun c => c.cosignerId == bytes id.val) with
  | none =>
    rw [hf] at ho
    cases o with
    | some _ => cases ho
    | none => simp
  | some sig =>
  have hsid : sig.cosignerId = bytes id.val := by simpa using List.find?_some hf
  rw [hf] at ho
  cases o with
  | none => cases ho
  | some octets =>
  simp only [Option.map_some, Option.some.injEq] at ho
  simp only [Option.any_some]
  unfold validFor validCosignature
  rw [hsid]
  refine WP.spec_bind (cosigner_spec s.ca h.ca id) ?_
  rintro o ⟨hc, hok⟩
  rw [← hc]
  cases o with
  | none => simp
  | some co =>
  simp only [Option.map_some]
  refine WP.spec_bind (valid_trust_anchor_id_spec id) ?_
  rintro b rfl
  cases hid : trustAnchorArcs (bytes id.val) with
  | none => simp
  | some coArcs =>
  simp only [Option.isSome_some, ite_true]
  refine WP.spec_bind (cosigned_subtree_spec id s.ca.ca_id hid h.arcs s.log_number s.proof.start
    s.proof.«end» s.expected) ?_
  rintro m ⟨hm1, hm2, hm3⟩
  have hco := hok co rfl
  refine WP.spec_bind (public_key_decode_spec co.key hco.key) ?_
  intro r hr
  rw [show (cosignerOf co).key = spkiOf co.key from rfl]
  rcases match_cases hr with ⟨key, key', rfl, hk, hrel⟩ | ⟨e, rfl, hk⟩
  swap
  · rw [hk]; simp
  rw [hk]
  simp only
  have hml : m.octets.val.length = 580 := by simp
  unfold core.array.Array.index
  simp only [core.ops.index.IndexSlice]
  refine WP.spec_bind (index_to_spec (Array.to_slice m.octets) m.len (by
    show m.len.val ≤ (Array.to_slice m.octets).val.length
    rw [Array.val_to_slice]; omega)) ?_
  intro message hmsg
  rw [Array.val_to_slice] at hmsg
  have hmm : bytes message.val = cosignedSubtree (originName coArcs)
      (originName (caArcs ++ [0, s.log_number.val])) s.proof.start.val s.proof.«end».val
      (bytes s.expected.val) := by rw [hmsg, hm3]
  have hsl := hlen octets rfl
  have hmlen : message.length ≤ 580 := by
    have := congrArg List.length hmm
    rw [bytes_length] at this
    show message.val.length ≤ 580
    omega
  have hum : 2 ^ 24 ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  refine WP.spec_bind (verify_signature_spec h.sound key key' hrel co.algorithm hco.algorithm
    message { unused := 0#u8, bytes := octets } (by show message.length + octets.length ≤ _; omega)) ?_
  intro x hx
  rw [hmm, h.proof.start, h.proof.stop] at hx
  rw [show (cosignerOf co).algorithm = algOf co.algorithm from rfl, ← ho]
  have eb : bitsOf { unused := 0#u8, bytes := octets } = ⟨0, bytes octets.val⟩ := rfl
  rw [eb] at hx
  rcases match_cases hx with ⟨_, _, rfl, hs, -⟩ | ⟨e, rfl, hs⟩
  · rw [hs]; simp [core.result.Result.is_ok, Except.toBool]
  · rw [hs]; simp [core.result.Result.is_ok, Except.toBool]

/-! ## The policy -/

/-- What a list of IDs holds at an index, for the tests `scan` runs. -/
def idAt (ids : Slice (Slice Std.U8)) (f : Bytes → Bool) (i : Nat) : Bool :=
  (ids.val[i]?).any fun s => f (bytes s.val)

theorem count_ids (ids : Slice (Slice Std.U8)) (f : Bytes → Bool) :
    (List.range ids.val.length).countP (idAt ids f) = ((idsOf ids).filter f).length := by
  unfold idAt idsOf
  generalize ids.val = l
  rw [← List.countP_eq_length_filter, List.countP_map]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons, List.countP_map, ← ih]
    rfl

theorem quorum_spec {V : Type} {inst : signature.Verifier V} {s : mtc.CosignedBy V}
    {q : X509.Spec.Mtc.MtcProof} {caArcs : List Nat} (h : CosignedOk inst s q caArcs) :
    (if s.ca.policy.quorum = 0#usize then ok true
      else do
        let n ← scan.count (mtc.Cosigned.Insts.X509_verifyScanTest inst)
          { subtree := s, ids := s.ca.policy.quorum_of } (Slice.len s.ca.policy.quorum_of)
        ok (n >= s.ca.policy.quorum) : Result Bool) ⦃ b =>
      b = decide (((idsOf s.ca.policy.quorum_of).filter (validIds s q caArcs).contains).length ≥
        s.ca.policy.quorum.val) ⦄ := by
  split
  · rename_i h0
    simp only [WP.spec_ok, h0]
    simp
  · have hl : (Slice.len s.ca.policy.quorum_of).val = s.ca.policy.quorum_of.val.length := by
      simp [Slice.length]
    refine WP.spec_bind (count_spec _ _ _
      (idAt s.ca.policy.quorum_of (validIds s q caArcs).contains) ?_) ?_
    · intro i hi
      change mtc.Cosigned.Insts.X509_verifyScanTest.at inst _ i ⦃ _ ⦄
      unfold mtc.Cosigned.Insts.X509_verifyScanTest.at
      dsimp only
      rw [hl] at hi
      step as ⟨id, hid⟩
      refine WP.spec_mono (cosigned_spec h id) ?_
      rintro b rfl
      unfold idAt
      rw [List.getElem?_eq_getElem hi, Option.any_some, hid]
    · intro n hn
      rw [hl, count_ids] at hn
      simp only [WP.spec_ok]
      rw [decide_eq_decide, ← hn]
      exact UScalar.le_equiv ..

theorem policy_satisfied_spec {V : Type} {inst : signature.Verifier V} {s : mtc.CosignedBy V}
    {q : X509.Spec.Mtc.MtcProof} {caArcs : List Nat} (h : CosignedOk inst s q caArcs) :
    mtc.CosignedBy.policy_satisfied inst s ⦃ b =>
      b = (caOf s.ca).policy.satisfied (validIds s q caArcs) ⦄ := by
  unfold mtc.CosignedBy.policy_satisfied X509.Spec.Mtc.CosignerPolicy.satisfied
  have hq := quorum_spec h
  have e1 : (caOf s.ca).policy.quorumOf = idsOf s.ca.policy.quorum_of := rfl
  have e2 : (caOf s.ca).policy.quorum = s.ca.policy.quorum.val := rfl
  rw [e1, e2]
  cases hr : s.ca.policy.required with
  | none =>
    have e3 : (caOf s.ca).policy.required = [bytes s.ca.ca_id.val] := by
      simp [caOf, policyOf, hr]
    rw [e3]
    simp only
    refine WP.spec_bind (cosigned_spec h s.ca.ca_id) ?_
    rintro b rfl
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    cases (validIds s q caArcs).contains (bytes s.ca.ca_id.val) with
    | false => simp
    | true =>
      simp only [ite_true, true_and]
      exact hq
  | some ids =>
    have e3 : (caOf s.ca).policy.required = idsOf ids := by
      simp [caOf, policyOf, hr]
    rw [e3]
    simp only
    have hl : (Slice.len ids).val = ids.val.length := by simp [Slice.length]
    refine WP.spec_bind (position_spec _ _ _
      (idAt ids fun id => !(validIds s q caArcs).contains id) ?_) ?_
    · intro i hi
      change mtc.Missing.Insts.X509_verifyScanTest.at inst _ i ⦃ _ ⦄
      unfold mtc.Missing.Insts.X509_verifyScanTest.at
      dsimp only
      rw [hl] at hi
      step as ⟨id, hid⟩
      refine WP.spec_bind (cosigned_spec h id) ?_
      rintro b rfl
      simp only [WP.spec_ok]
      unfold idAt
      rw [List.getElem?_eq_getElem hi, Option.any_some, hid]
      cases hb : (validIds s q caArcs).contains (bytes (ids.val[i.val]).val) <;> simpa using hb
    · intro o ho
      rw [hl] at ho
      have hf := position_find ids.val (fun s' => !(validIds s q caArcs).contains (bytes s'.val)) o ho
      have hall : (idsOf ids).all (validIds s q caArcs).contains = o.isNone := by
        unfold idsOf
        rw [List.all_map, List.all_eq_not_any_not, ← List.isSome_find?]
        rw [show (fun x => !((validIds s q caArcs).contains ∘ fun s : Slice Std.U8 => bytes s.val) x) =
          fun s' => !(validIds s q caArcs).contains (bytes s'.val) from rfl, hf]
        cases o with
        | none => rfl
        | some k => rw [Option.bind_some, List.getElem?_eq_getElem ho.1]; rfl
      rw [hall]
      cases o with
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ite_true, true_and]
        exact hq
      | some k => simp [core.option.Option.is_none]

theorem check_subtree_spec {V : Type} {inst : signature.Verifier V} {s : mtc.CosignedBy V}
    {q : X509.Spec.Mtc.MtcProof} {caArcs : List Nat} (h : CosignedOk inst s q caArcs) :
    mtc.check_subtree inst s ⦃ x => Match (fun _ _ => True) x
      (checkSubtree (caOf s.ca) q caArcs s.log_number.val (bytes s.expected.val)) ⦄ := by
  unfold mtc.check_subtree checkSubtree
  refine WP.spec_bind (trusted_subtree_spec s.ca.trusted_subtrees s.log_number s.proof.start
    s.proof.«end») ?_
  rintro o ⟨hk, hf⟩
  rw [h.proof.start, h.proof.stop] at hf
  rw [show (caOf s.ca).trustedSubtrees = s.ca.trusted_subtrees.val.map subtreeOf from rfl, hf]
  cases o with
  | none =>
    simp only [Option.bind_none]
    refine WP.spec_bind (policy_satisfied_spec h) ?_
    rintro b rfl
    rw [show (q.signatures.filter (validCosignature (caOf s.ca) (caArcs ++ [0, s.log_number.val])
      q.start q.stop (bytes s.expected.val))).map (·.cosignerId) = validIds s q caArcs from rfl]
    cases (caOf s.ca).policy.satisfied (validIds s q caArcs) <;> simp [errE]
  | some k =>
    have hk := hk k rfl
    simp only [Option.bind_some, List.getElem?_eq_getElem hk, Option.map_some]
    step as ⟨t, ht⟩
    rw [array_eq_spec, bind_ok, ← ht]
    rw [show (subtreeOf t).hash = bytes t.hash.val from rfl]
    by_cases he : bytes t.hash.val = bytes s.expected.val
    · simp [he]
    · simp [he, errE]

/-- **`verify_mtc_signature` is the specification's `verifyMtcSignature`**, for every CA and
certificate that decoded, with a verifier that is sound. -/
theorem verify_mtc_signature_spec {V : Type} {inst : signature.Verifier V} {v : V}
    (hv : Sound inst v) (ca : mtc.MtcCa) (hca : CaOk ca) (c : cert.Certificate) (hc : CertOk c) :
    mtc.verify_mtc_signature inst v ca c ⦃ x =>
      Match (fun _ _ => True) x (verifyMtcSignature (caOf ca) (certOf c)) ⦄ := by
  unfold mtc.verify_mtc_signature
  rw [verifyMtcSignature_eq]
  matches (proof_of_spec c hc) with p q hs1 hr1
  obtain ⟨hp, hfit⟩ := hr1
  rw [show (certOf c).tbs.serial = intOf c.tbs.serial from rfl]
  matches (log_position_spec ca c.tbs.serial _ hc.tbs.serial) with a b hs2 hr2
  subst hr2
  matches (subtree_hash_spec ca c hc hp hfit a.2) with e d hs3 hr3
  obtain ⟨he, ha⟩ := hr3
  rw [he]
  exact check_subtree_spec (s := ⟨v, ca, p, a.1, e⟩) ⟨hv, hca, hp, ha⟩

end X509Verify
