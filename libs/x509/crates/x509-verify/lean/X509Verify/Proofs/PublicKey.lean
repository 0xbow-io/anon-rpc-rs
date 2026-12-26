import X509Verify.Proofs.Keys

/-!
# Decoding a `SubjectPublicKeyInfo`'s key
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## RSA keys -/

/-- The two INTEGERs of an `RSAPublicKey`'s SEQUENCE. -/
def rsaIntegers : Parser (Int × Int) := do pure (← integer, ← integer)

/-- The specification's key for a modulus and an exponent. -/
def toKey (ne : Int × Int) : Except X509.Spec.Error Rsa.Spec.PublicKey :=
  match (Rsa.Spec.Asn1.RSAPublicKey.mk ne.1 ne.2).toPublicKey with
  | some k => .ok k
  | none => .error .publicKeyEncoding

theorem rsaPublicKey_eq (b : Bytes) : rsaPublicKey b =
    (parseAll (do
      let s ← element tagSequence
      StateT.lift (parseAll rsaIntegers s.contents)) b >>= toKey) := by
  unfold rsaPublicKey
  congr 1

/-- A pair of INTEGER contents and the integers they encode. -/
def IntsRel (a : Slice Std.U8 × Slice Std.U8) (b : Int × Int) : Prop :=
  decodeInteger (bytes a.1.val) = .ok b.1 ∧ decodeInteger (bytes a.2.val) = .ok b.2

theorem rsa_integers_spec (c : Slice Std.U8) :
    signature.rsa_integers c ⦃ x => Match IntsRel x (parseAll rsaIntegers (bytes c.val)) ⦄ := by
  unfold signature.rsa_integers rsaIntegers
  accepted
  reads (integer_spec (inBounds_new c)) with n i r1 hs1 hr1 hb1
  reads (integer_spec hb1) with e j r2 hs2 hr2 hb2
  finishes hb2
  simp only [WP.spec_ok, match_ok_ok]
  obtain ⟨rfl, h1⟩ := hr1
  obtain ⟨rfl, h2⟩ := hr2
  exact ⟨h1, h2⟩

theorem max_exponent : signature.MAX_RSA_EXPONENT ⦃ i => i.val = 2 ^ 33 - 1 ⦄ := by
  unfold signature.MAX_RSA_EXPONENT
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi, U128.size, U128.numBits]; decide

/-- The specification's reading of an RSA key and the profile's policy on it. -/
def rsaKey (b : Bytes) : Except X509.Spec.Error Rsa.Spec.PublicKey :=
  rsaPublicKey b >>= fun k => if rsaKeyAllowed k then .ok k else .error .rsaKeyPolicy

theorem decodeInteger_osn {c : Slice Std.U8} {i : Int} (h : decodeInteger (bytes c.val) = .ok i)
    (hi : ¬ i < 0) : i.toNat = RsaVerify.osn c.val := by
  have := rsaIntOf_eq h
  subst this
  have hn := mt (RsaVerify.intOf_neg c.val).mpr hi
  rw [RsaVerify.intOf, ite_eq_right hn, Int.toNat_natCast]

theorem rsa_public_key_spec (key : Slice Std.U8) :
    signature.rsa_public_key key ⦃ x => Match (fun _ _ => True) x (rsaKey (bytes key.val)) ⦄ := by
  unfold signature.rsa_public_key rsaKey
  rw [rsaPublicKey_eq]
  accepted
  reads (element_spec (inBounds_new key) der.SEQUENCE tag_SEQUENCE) with s t r hs hr hb
  rcases hr with ⟨⟨rfl, hw⟩, _⟩
  matches (by simpa only [parseAll_eq] using rsa_integers_spec s.contents) with p q hs2 hr2
  obtain ⟨n, e⟩ := p
  obtain ⟨n', e'⟩ := q
  obtain ⟨hn, he⟩ := hr2
  finishes hb
  simp only at hn he
  refine WP.spec_bind (is_negative_spec n hn) ?_
  rintro _ rfl
  unfold toKey Rsa.Spec.Asn1.RSAPublicKey.toPublicKey
  by_cases h1 : n' < 0
  · simp only [h1, decide_true, ite_true, true_or, cert_bind_err, WP.spec_ok]; exact rfl
  simp only [h1, decide_false, Bool.false_eq_true, ite_false, false_or]
  refine WP.spec_bind (is_negative_spec e he) ?_
  rintro _ rfl
  by_cases h2 : e' < 0
  · simp only [h2, decide_true, ite_true, cert_bind_err, WP.spec_ok]; exact rfl
  simp only [h2, decide_false, Bool.false_eq_true, ite_false, cert_bind_ok]
  refine WP.spec_bind (modulus_size_allowed_spec n) ?_
  rintro _ rfl
  rw [← decodeInteger_osn hn h1]
  simp only [rsaKeyAllowed, Rsa.Spec.PublicKey.modBits]
  by_cases h3 : 2048 ≤ Rsa.Spec.bitLength n'.toNat ∧ Rsa.Spec.bitLength n'.toNat ≤ 8192
  · simp only [h3, and_self, decide_true, ite_true, true_and]
    refine WP.spec_bind (integer_to_u128_spec e e' he) ?_
    intro o ho
    by_cases h4 : e' < 2 ^ 128
    · rw [ite_eq_left ⟨by omega, h4⟩] at ho
      cases o with
      | none => cases ho
      | some v =>
        simp only [Option.map_some, Option.some.injEq] at ho
        refine WP.spec_bind max_exponent ?_
        intro m hm
        have e1 : (v ≤ m) ↔ e'.toNat ≤ 2 ^ 33 - 1 := by
          rw [← hm, ← ho, Int.toNat_natCast]; exact Iff.rfl
        by_cases h5 : e'.toNat ≤ 2 ^ 33 - 1
        · simp only [e1.mpr h5, h5, decide_true, ite_true, WP.spec_ok, match_ok_ok]
        · simp only [mt e1.mp h5, h5, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
          exact rfl
    · rw [ite_eq_right (by tauto)] at ho
      cases o with
      | some v => cases ho
      | none =>
        have h5 : ¬ e'.toNat ≤ 2 ^ 33 - 1 := by omega
        simp only [h5, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
        exact rfl
  · have : ¬ (2048 ≤ Rsa.Spec.bitLength n'.toNat ∧ Rsa.Spec.bitLength n'.toNat ≤ 8192 ∧
        e'.toNat ≤ 2 ^ 33 - 1) := by tauto
    simp only [h3, this, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
    exact rfl

/-! ## Identifiers -/

theorem oid_ec : decodeOid (bytes signature.ID_EC_PUBLIC_KEY.val) = .ok idEcPublicKey := by
  oid_const signature.ID_EC_PUBLIC_KEY [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]
theorem oid_p256 : decodeOid (bytes signature.SECP256R1.val) = .ok secp256r1 := by
  oid_const signature.SECP256R1 [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]
theorem oid_p384 : decodeOid (bytes signature.SECP384R1.val) = .ok secp384r1 := by
  oid_const signature.SECP384R1 [0x2b, 0x81, 0x04, 0x00, 0x22]
theorem oid_ed25519 : decodeOid (bytes signature.ID_ED25519.val) = .ok idEd25519 := by
  oid_const signature.ID_ED25519 [0x2b, 0x65, 0x70]
theorem oid_rsa : decodeOid (bytes signature.RSA_ENCRYPTION.val) =
    .ok Rsa.Spec.Asn1.rsaEncryption := by
  oid_const signature.RSA_ENCRYPTION [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]

theorem oid_44 : ∃ a, signature.ID_ML_DSA_44 = ok a ∧ decodeOid (bytes a.val) = .ok idMlDsa44 :=
  ⟨Array.to_slice (Array.make 9#usize [96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 3#u8, 17#u8]),
    by simp only [signature.ID_ML_DSA_44, signature.ml_dsa, bind_ok], by
      have : bytes (Array.to_slice (Array.make 9#usize
        [96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 3#u8, 17#u8])).val =
          [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 17] := by
        simp [bytes, Array.make, Array.val_to_slice]; decide
      rw [this]; decide +kernel⟩
theorem oid_65 : ∃ a, signature.ID_ML_DSA_65 = ok a ∧ decodeOid (bytes a.val) = .ok idMlDsa65 :=
  ⟨Array.to_slice (Array.make 9#usize [96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 3#u8, 18#u8]),
    by simp only [signature.ID_ML_DSA_65, signature.ml_dsa, bind_ok], by
      have : bytes (Array.to_slice (Array.make 9#usize
        [96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 3#u8, 18#u8])).val =
          [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 18] := by
        simp [bytes, Array.make, Array.val_to_slice]; decide
      rw [this]; decide +kernel⟩
theorem oid_87 : ∃ a, signature.ID_ML_DSA_87 = ok a ∧ decodeOid (bytes a.val) = .ok idMlDsa87 :=
  ⟨Array.to_slice (Array.make 9#usize [96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 3#u8, 19#u8]),
    by simp only [signature.ID_ML_DSA_87, signature.ml_dsa, bind_ok], by
      have : bytes (Array.to_slice (Array.make 9#usize
        [96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 3#u8, 19#u8])).val =
          [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, 19] := by
        simp [bytes, Array.make, Array.val_to_slice]; decide
      rw [this]; decide +kernel⟩

def setOf : signature.MlDsaSet → MlDsaSet
  | .MlDsa44 => .mlDsa44
  | .MlDsa65 => .mlDsa65
  | .MlDsa87 => .mlDsa87

theorem ml_dsa_set_spec {o : Slice Std.U8} (ho : decodeOid (bytes o.val) = .ok (arcs o)) :
    signature.MlDsaSet.of o ⦃ r => r.map setOf = mlDsaSetOf (arcs o) ⦄ := by
  obtain ⟨a, ha, ka⟩ := oid_44
  obtain ⟨b, hb, kb⟩ := oid_65
  obtain ⟨c, hc, kc⟩ := oid_87
  unfold signature.MlDsaSet.of mlDsaSetOf
  simp only [ha, hb, hc, bind_ok, eq_const ho ka, eq_const ho kb,
    eq_const ho kc, decide_eq_true_eq]
  split
  · simp [WP.spec_ok, setOf]
  split
  · simp [WP.spec_ok, setOf]
  split <;> simp [WP.spec_ok, setOf]

theorem is_spec {a : cert.AlgorithmIdentifier} (ha : AlgOk a) {c : Slice Std.U8} {j : List Nat}
    (hc : decodeOid (bytes c.val) = .ok j) :
    cert.AlgorithmIdentifier.is a c = ok (decide (arcs a.algorithm = j)) := by
  unfold cert.AlgorithmIdentifier.is
  exact eq_const ha.oid hc

theorem octets_bits (b : der.BitString) : der.BitString.octets b ⦃ o =>
    o.map (fun s => bytes s.val) = (bitsOf b).octets? ∧ ∀ s, o = some s → s = b.bytes ⦄ := by
  unfold der.BitString.octets BitString.octets? bitsOf
  by_cases h : b.unused = 0#u8
  · simp [h, WP.spec_ok]
  · have : ¬ b.unused.val = 0 := fun hv => h (UScalar.eq_of_val_eq hv)
    simp [h, this, WP.spec_ok]

theorem require_absent_spec (a : cert.AlgorithmIdentifier) :
    signature.require_absent a ⦃ x => Match (fun _ _ => True) x (requireAbsent (algOf a)) ⦄ := by
  unfold signature.require_absent requireAbsent
  cases h : a.parameters <;> simp [algOf, h, WP.spec_ok, cert_pure_eq, cert_throw_eq, errE]

/-! ## Elliptic curve keys -/

def curveOf : signature.Curve → EcCurve
  | .P256 => .p256
  | .P384 => .p384

/-- The specification's reading of a namedCurve. -/
def namedCurve (p : X509.Spec.Der.Tlv) : Except X509.Spec.Error EcCurve :=
  if p.tag ≠ tagOid then .error .algorithmParameters
  else liftDer (decodeOid p.contents) >>= fun c =>
    if c = secp256r1 then .ok .p256 else if c = secp384r1 then .ok .p384
    else .error .unsupportedAlgorithm

theorem named_curve_spec (e : reader.Element) :
    signature.named_curve e ⦃ x => Match (fun a b => b = curveOf a) x (namedCurve (elt e)) ⦄ := by
  unfold signature.named_curve namedCurve
  tags
  rw [tag_ne, bind_ok, elt_tag, elt_contents, show tag (utag 6#u32) = tagOid from rfl]
  by_cases ht : tag e.tag = tagOid
  · simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ne_eq, not_true]
    agrees (check_oid_spec e.contents) with u v hs hr
    rw [eq_const hs oid_p256, bind_ok]
    by_cases h1 : v = secp256r1
    · simp [h1, WP.spec_ok, curveOf]
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
      rw [eq_const hs oid_p384, bind_ok]
      by_cases h2 : v = secp384r1
      · simp [h2, WP.spec_ok, curveOf]
      · simp only [h2, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]; exact rfl
  · simp only [ht, decide_false, Bool.not_false, ite_true, ne_eq, not_false_eq_true, WP.spec_ok]
    exact rfl

/-- What decoding guarantees about a key's octets, by key type. -/
def KeyRel : signature.PublicKey → PublicKey → Prop
  | .Ec c k, .ec c' p => c' = curveOf c ∧ p = bytes k.val ∧
      p.length = 2 * (curveOf c).curve.fieldLen + 1 ∧ p.head? = some 0x04
  | .Ed25519 k, .ed25519 p => p = bytes k.val ∧ p.length = 32
  | .Rsa u k, .rsa u' r => u' = RsaVerify.keyAlgOf u ∧ RsaVerify.KeySaltOk u ∧
      rsaPublicKey (bytes k.val) = .ok r ∧ rsaKeyAllowed r = true
  | .MlDsa s k, .mlDsa s' p => s' = setOf s ∧ p = bytes k.val ∧ p.length = s'.params.pkLen
  | _, _ => False

/-- The specification's reading of an elliptic curve key. -/
def ecKey (a : X509.Spec.AlgorithmIdentifier) (key : Bytes) : Except X509.Spec.Error PublicKey :=
  match a.parameters with
  | none => .error .algorithmParameters
  | some p => namedCurve p >>= fun curve =>
    if key.length ≠ 2 * curve.curve.fieldLen + 1 ∨ key.head? ≠ some 0x04 then
      .error .publicKeyEncoding
    else .ok (.ec curve key)

theorem field_len_spec (c : signature.Curve) :
    signature.Curve.field_len c ⦃ i => i.val = (curveOf c).curve.fieldLen ∧ i.val ≤ 48 ⦄ := by
  cases c <;> simp only [signature.Curve.field_len, WP.spec_ok, curveOf] <;> decide +kernel

theorem ec_public_key_spec (a : cert.AlgorithmIdentifier) (key : Slice Std.U8) :
    signature.ec_public_key a key ⦃ x => Match KeyRel x (ecKey (algOf a) (bytes key.val)) ⦄ := by
  unfold signature.ec_public_key ecKey
  cases hp : a.parameters with
  | none => simp only [algOf, hp, Option.map_none, WP.spec_ok]; exact rfl
  | some e =>
    simp only [algOf, hp, Option.map_some]
    matches (named_curve_spec e) with c c' hs hr
    subst hr
    refine WP.spec_bind (field_len_spec c) ?_
    rintro i ⟨hi, hi48⟩
    step as ⟨j, hj⟩
    step as ⟨l, hl⟩
    have hl' : l.val = 2 * (curveOf c).curve.fieldLen + 1 := by rw [hl, hj, ← hi]
    have hlen : (bytes key.val).length = key.length := by simp [bytes, Slice.length]
    rw [hlen, ← hl']
    by_cases h1 : key.length = l.val
    · have hne : (Slice.len key != l) = false := by
        simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by simpa using h1)
      have hpos : 0 < key.length := by omega
      simp only [hne, Bool.false_eq_true, ite_false, h1, ne_eq, not_true, false_or]
      rw [index_usize_spec key 0#usize hpos, bind_ok]
      obtain ⟨b, rest, hk⟩ : ∃ b rest, key.val = b :: rest :=
        List.exists_cons_of_length_pos hpos
      have hb : byte b = 0x04 ↔ b = 4#u8 := by
        rw [← UInt8.toNat_inj, byte_toNat]
        exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]; rfl⟩
      simp only [hk, bytes, List.map_cons, List.head?_cons, Option.some.injEq, hb]
      by_cases h4 : b = 4#u8
      · simp [h4, WP.spec_ok, KeyRel]
        refine ⟨by rw [← h4, hk]; rfl, ?_, by decide⟩
        have := hlen.trans h1
        rw [hk, hl'] at this
        simpa [bytes] using this
      · simp [h4, WP.spec_ok, errE]
    · have hne : (Slice.len key != l) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; apply h1; rw [← h]; rfl
      simp only [hne, ite_true, h1, ne_eq, not_false_eq_true, true_or, WP.spec_ok]; exact rfl

/-! ## `PublicKey::decode` -/

/-- The specification's reading of an RSA key with its algorithm. -/
def rsaSubjectKey (a : X509.Spec.AlgorithmIdentifier) (key : Bytes) :
    Except X509.Spec.Error PublicKey :=
  rsaAlgorithm a >>= fun i =>
    (Rsa.Spec.X509.keyAlgorithm i).mapError .rsaAlgorithm >>= fun use =>
      rsaKey key >>= fun k => .ok (.rsa use k)

theorem publicKey_decode_eq (s : X509.Spec.Spki) : PublicKey.decode s =
    match s.publicKey.octets? with
    | none => .error .publicKeyEncoding
    | some key =>
      if s.algorithm.algorithm = idEcPublicKey then ecKey s.algorithm key
      else if s.algorithm.algorithm = idEd25519 then requireAbsent s.algorithm >>= fun _ =>
        if key.length ≠ 32 then .error .publicKeyEncoding else .ok (.ed25519 key)
      else match mlDsaSetOf s.algorithm.algorithm with
      | some set => requireAbsent s.algorithm >>= fun _ =>
        if key.length ≠ set.params.pkLen then .error .publicKeyEncoding else .ok (.mlDsa set key)
      | none =>
        if s.algorithm.algorithm = Rsa.Spec.Asn1.rsaEncryption ∨
            s.algorithm.algorithm = Rsa.Spec.Asn1.idRsassaPss then rsaSubjectKey s.algorithm key
        else .error .unsupportedAlgorithm := by
  unfold PublicKey.decode
  cases s.publicKey.octets? with
  | none => rfl
  | some key =>
    simp only
    split
    · unfold ecKey
      cases s.algorithm.parameters with
      | none => rfl
      | some p =>
        unfold namedCurve
        simp only
        by_cases ht : p.tag ≠ tagOid
        · rw [ite_eq_left ht, ite_eq_left ht]; rfl
        · rw [ite_eq_right ht, ite_eq_right ht]
          cases decodeOid p.contents with
          | error e => rfl
          | ok c =>
            simp only [liftDer_ok, cert_bind_ok]
            by_cases h1 : c = secp256r1
            · simp only [h1, ite_true]; rfl
            · simp only [h1, ite_false]
              by_cases h2 : c = secp384r1
              · simp only [h2, ite_true]; rfl
              · simp only [h2, ite_false]; rfl
    split
    · cases requireAbsent s.algorithm <;> rfl
    cases mlDsaSetOf s.algorithm.algorithm with
    | some set => simp only; cases requireAbsent s.algorithm <;> rfl
    | none =>
      simp only
      split
      · unfold rsaSubjectKey rsaKey
        cases rsaAlgorithm s.algorithm with
        | error e => rfl
        | ok i =>
          simp only [cert_bind_ok]
          cases (Rsa.Spec.X509.keyAlgorithm i).mapError Error.rsaAlgorithm with
          | error e => rfl
          | ok u =>
            simp only [cert_bind_ok]
            cases rsaPublicKey key with
            | error e => rfl
            | ok k => 
              simp only [cert_bind_ok]
              cases rsaKeyAllowed k <;> rfl
      · rfl

theorem algErr_eq (e : rsa_verify.x509.AlgorithmError) : RsaVerify.algErrorOf e = algErr e := by
  cases e with
  | Pss e => cases e <;> rfl
  | _ => rfl

theorem rsa_subject_key_spec (a : cert.AlgorithmIdentifier) (ha : AlgOk a) (key : Slice Std.U8) :
    (do
      let r ← signature.rsa_parameters a
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue ai =>
        let r1 ← rsa_verify.x509.key_algorithm ai
        match r1 with
        | core.result.Result.Ok usage =>
          let r2 ← signature.rsa_public_key key
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (signature.PublicKey.Rsa usage key))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              signature.PublicKey (core.convert.FromSame error.Error) residual
        | core.result.Result.Err e => ok (core.result.Result.Err (error.Error.RsaAlgorithm e))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          signature.PublicKey (core.convert.FromSame error.Error) residual) ⦃ x =>
      Match KeyRel x (rsaSubjectKey (algOf a) (bytes key.val)) ⦄ := by
  unfold rsaSubjectKey
  matches (rsa_parameters_spec a ha) with i j hs hr
  obtain ⟨rfl, hi⟩ := hr
  refine WP.spec_bind (RsaVerify.key_algorithm_spec i) ?_
  rintro r ⟨hsalt, hr⟩
  rw [← hr]
  cases r with
  | Err e =>
    simp only [RsaVerify.exceptOf, WP.spec_ok, algErr_eq]
    exact rfl
  | Ok u =>
    simp only [RsaVerify.exceptOf, Except.mapError, cert_bind_ok]
    matches (rsa_public_key_spec key) with v k hk hv
    simp only [WP.spec_ok, match_ok_ok]
    unfold rsaKey at hk
    cases hp : rsaPublicKey (bytes key.val) with
    | error e => rw [hp] at hk; cases hk
    | ok k' =>
      rw [hp, cert_bind_ok] at hk
      split at hk
      · rename_i hal
        cases hk
        exact ⟨rfl, hsalt u rfl, hp, hal⟩
      · cases hk

theorem public_key_len_spec (set : signature.MlDsaSet) :
    signature.MlDsaSet.public_key_len set ⦃ i => i.val = (setOf set).params.pkLen ⦄ := by
  cases set <;> simp only [signature.MlDsaSet.public_key_len, WP.spec_ok, setOf] <;> decide +kernel

/-- **`PublicKey::decode` accepts the keys the specification accepts**, with its refusals. -/
theorem public_key_decode_spec (s : cert.Spki) (hs : SpkiOk s) :
    signature.PublicKey.decode s ⦃ x => Match KeyRel x (PublicKey.decode (spkiOf s)) ⦄ := by
  unfold signature.PublicKey.decode
  rw [publicKey_decode_eq]
  have ha := hs.algorithm
  refine WP.spec_bind (octets_bits s.public_key) ?_
  rintro o ⟨ho, -⟩
  simp only [spkiOf, ← ho]
  cases o with
  | none => simp only [Option.map_none, WP.spec_ok]; exact rfl
  | some key =>
    have hlen : (bytes key.val).length = key.length := by simp [bytes, Slice.length]
    simp only [Option.map_some, is_spec ha oid_ec, bind_ok, decide_eq_true_eq, is_spec ha oid_ed25519,
      is_spec ha oid_rsa, is_spec ha oid_pss,
      show (algOf s.algorithm).algorithm = arcs s.algorithm.algorithm from rfl]
    split
    · exact ec_public_key_spec _ _
    split
    · matches (require_absent_spec s.algorithm) with u v hs2 hr2
      simp only [hlen]
      by_cases h : key.length = 32
      · have hne : (Slice.len key != 32#usize) = false := by
          simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq h
        simp only [hne, Bool.false_eq_true, ite_false, h, ne_eq, not_true, WP.spec_ok]
        exact ⟨rfl, by rw [hlen, h]⟩
      · have hne : (Slice.len key != 32#usize) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h'; exact h (congrArg UScalar.val h')
        simp only [hne, ite_true, h, ne_eq, not_false_eq_true, WP.spec_ok]; exact rfl
    · refine WP.spec_bind (ml_dsa_set_spec ha.oid) ?_
      intro o ho
      rw [← ho]
      cases o with
      | some set =>
        simp only [Option.map_some]
        matches (require_absent_spec s.algorithm) with u v hs2 hr2
        refine WP.spec_bind (public_key_len_spec set) ?_
        intro l hl
        simp only [hlen, ← hl]
        by_cases h : key.length = l.val
        · have hne : (Slice.len key != l) = false := by
            simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq h
          simp only [hne, Bool.false_eq_true, ite_false, h, ne_eq, not_true, WP.spec_ok]
          exact ⟨rfl, rfl, by rw [hlen, h, hl]⟩
        · have hne : (Slice.len key != l) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h'; exact h (congrArg UScalar.val h')
          simp only [hne, ite_true, h, ne_eq, not_false_eq_true, WP.spec_ok]; exact rfl
      | none =>
        simp only [Option.map_none]
        split
        · rename_i h
          rw [ite_eq_left (Or.inl h)]
          exact rsa_subject_key_spec _ ha _
        split
        · rename_i h
          rw [ite_eq_left (Or.inr h)]
          exact rsa_subject_key_spec _ ha _
        · rename_i h1 h2
          rw [ite_eq_right (by tauto)]
          simp only [WP.spec_ok]; exact rfl

end X509Verify
