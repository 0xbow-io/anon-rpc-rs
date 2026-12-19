/-
`src/x509.rs` against RFC 4055 and RFC 8017 appendices A.2 and B.1: algorithm identifiers resolve to
the specification's algorithms, a key's restriction is section 3.3's check, and a signature
algorithm's `verify` is the specification's operation.
-/
import RsaVerify.Proofs.Asn1
import RsaVerify.Proofs.Verify

open Aeneas Aeneas.Std Result
open rsa_verify
open Rsa.Spec.X509 (hashIdOf)

namespace RsaVerify

/-! ## The specification's values for the Rust ones -/

def simpleOf : asn1.SimpleParameters → Rsa.Spec.Asn1.SimpleParameters
  | .Absent => .absent
  | .Null => .null
  | .Other der => .other (oct der.val)

def hashAlgOf (h : asn1.HashAlgorithm) : Rsa.Spec.Asn1.HashAlgorithm :=
  ⟨oidOf h.algorithm.val, simpleOf h.parameters⟩

def maskGenParamsOf : asn1.MaskGenParameters → Rsa.Spec.Asn1.MaskGenParameters
  | .Absent => .absent
  | .HashAlgorithm h => .hashAlgorithm (hashAlgOf h)
  | .Other der => .other (oct der.val)

def maskGenOf (m : asn1.MaskGenAlgorithm) : Rsa.Spec.Asn1.MaskGenAlgorithm :=
  ⟨oidOf m.algorithm.val, maskGenParamsOf m.parameters⟩

def pssParamsOf (p : asn1.RsassaPssParams) : Rsa.Spec.Asn1.RsassaPssParams :=
  ⟨p.hash_algorithm.map hashAlgOf, p.mask_gen_algorithm.map maskGenOf,
    p.salt_length.map (fun s => intOf s.val), p.trailer_field.map (fun t => intOf t.val)⟩

def algParamsOf : asn1.AlgorithmParameters → Rsa.Spec.Asn1.AlgorithmParameters
  | .Absent => .absent
  | .Null => .null
  | .RsassaPss p => .rsassaPss (pssParamsOf p)
  | .Other der => .other (oct der.val)

def identifierOf (a : asn1.AlgorithmIdentifier) : Rsa.Spec.Asn1.AlgorithmIdentifier :=
  ⟨oidOf a.algorithm.val, algParamsOf a.parameters⟩

def paramsErrorOf : x509.ParamsError → Rsa.Spec.X509.ParamsError
  | .HashUnknown => .hashUnknown
  | .HashParameters => .hashParameters
  | .MaskGenUnknown => .maskGenUnknown
  | .MaskGenParameters => .maskGenParameters
  | .SaltLengthNegative => .saltLengthNegative
  | .TrailerField => .trailerField

def algErrorOf : x509.AlgorithmError → Rsa.Spec.X509.AlgorithmError
  | .UnknownAlgorithm => .unknownAlgorithm
  | .Parameters => .parameters
  | .Pss e => .pss (paramsErrorOf e)

def useErrorOf : x509.UseError → Rsa.Spec.X509.UseError
  | .PssKeyOnly => .pssKeyOnly
  | .HashDiffers => .hashDiffers
  | .MgfHashDiffers => .mgfHashDiffers
  | .SaltLengthShorter => .saltLengthShorter

/-- Resolved options; the salt length is nonnegative, which `resolve` checks (`SaltOk`). -/
def pssIdOf (p : x509.PssParamsId) : Rsa.Spec.X509.PssParamsId :=
  ⟨idS p.hash, idS p.mgf_hash, (intOf p.salt_length.val).toNat⟩

def SaltOk (p : x509.PssParamsId) : Prop := 0 ≤ intOf p.salt_length.val

def keyAlgOf : x509.KeyAlgorithm → Rsa.Spec.X509.KeyAlgorithm
  | .RsaEncryption => .rsaEncryption
  | .RsassaPss r => .rsassaPss (r.map pssIdOf)

def sigAlgOf : x509.SignatureAlgorithm → Rsa.Spec.X509.SignatureAlgorithm
  | .Pss p => .pss (pssIdOf p)
  | .Pkcs1v15 h => .pkcs1v15 (idS h)

def KeySaltOk : x509.KeyAlgorithm → Prop
  | .RsaEncryption => True
  | .RsassaPss r => ∀ p, r = some p → SaltOk p

def SigSaltOk : x509.SignatureAlgorithm → Prop
  | .Pss p => SaltOk p
  | .Pkcs1v15 _ => True

/-- A Rust result read as the specification's. -/
def exceptOf {α β ε δ : Type} (f : α → β) (g : ε → δ) : core.result.Result α ε → Except δ β
  | .Ok a => .ok (f a)
  | .Err e => .error (g e)

/-! ## Identifiers -/

theorem hash_id_of_spec (o : asn1.Oid) :
    x509.hash_id_of o ⦃ r => r.map idS = hashIdOf (oidOf o.val) ⦄ := by
  unfold x509.hash_id_of hashIdOf
  simp only [lift, bind_ok, is_idSha1, is_idSha224, is_idSha256, is_idSha384, is_idSha512,
    is_idSha512_224, is_idSha512_256, decide_eq_true_eq]
  repeat' split
  all_goals simp [WP.spec_ok, idS]

theorem pkcs1v15_hash_of_spec (o : asn1.Oid) :
    x509.pkcs1v15_hash_of o ⦃ r =>
      r.map (fun p => (idS p.1, p.2)) = Rsa.Spec.X509.pkcs1v15HashOf (oidOf o.val) ⦄ := by
  unfold x509.pkcs1v15_hash_of Rsa.Spec.X509.pkcs1v15HashOf
  simp only [lift, bind_ok, is_sha1WithRSAEncryption, is_sha224WithRSAEncryption,
    is_sha256WithRSAEncryption, is_sha384WithRSAEncryption, is_sha512WithRSAEncryption,
    is_sha512_224WithRSAEncryption, is_sha512_256WithRSAEncryption, decide_eq_true_eq]
  repeat' split
  all_goals simp [WP.spec_ok, idS]

theorem hash_resolve_spec (h : asn1.HashAlgorithm) :
    x509.HashAlgorithm.resolve h ⦃ r => exceptOf idS paramsErrorOf r = (hashAlgOf h).resolve ⦄ := by
  unfold x509.HashAlgorithm.resolve
  step with hash_id_of_spec h.algorithm as ⟨o, ho⟩
  unfold Rsa.Spec.Asn1.HashAlgorithm.resolve
  simp only [hashAlgOf, ← ho]
  cases o with
  | none => simp [WP.spec_ok, exceptOf, paramsErrorOf]; rfl
  | some id =>
    cases h.parameters <;> simp [WP.spec_ok, exceptOf, paramsErrorOf, simpleOf] <;> rfl

theorem mask_gen_resolve_spec (m : asn1.MaskGenAlgorithm) :
    x509.MaskGenAlgorithm.resolve m ⦃ r => exceptOf idS paramsErrorOf r =
      (if (maskGenOf m).algorithm ≠ Rsa.Spec.Asn1.idMgf1 then .error .maskGenUnknown
        else match (maskGenOf m).parameters with
          | .hashAlgorithm h => h.resolve
          | .absent | .other _ => .error .maskGenParameters) ⦄ := by
  unfold x509.MaskGenAlgorithm.resolve
  simp only [lift, bind_ok, is_idMgf1, decide_eq_true_eq, maskGenOf]
  split
  · rename_i h
    simp only [h, ne_eq, not_true_eq_false, ite_false]
    cases m.parameters with
    | HashAlgorithm a => exact hash_resolve_spec a
    | _ => simp [WP.spec_ok, exceptOf, paramsErrorOf, maskGenParamsOf]
  · rename_i h
    simp [h, WP.spec_ok, exceptOf, paramsErrorOf]

/-- The specification's salt length and trailer field checks, after both hashes. -/
def saltTrailer (salt trailer : Option Int) (hash mgf : Rsa.Spec.HashId) :
    Except Rsa.Spec.X509.ParamsError Rsa.Spec.X509.PssParamsId :=
  if salt.getD 20 < 0 then .error .saltLengthNegative
  else if trailer.getD 1 ≠ 1 then .error .trailerField
  else .ok ⟨hash, mgf, (salt.getD 20).toNat⟩

/-- `mgf1`'s hash of a `MaskGenAlgorithm`. -/
def maskHash (m : Rsa.Spec.Asn1.MaskGenAlgorithm) : Except Rsa.Spec.X509.ParamsError Rsa.Spec.HashId :=
  if m.algorithm ≠ Rsa.Spec.Asn1.idMgf1 then .error .maskGenUnknown
  else match m.parameters with
    | .hashAlgorithm h => h.resolve
    | .absent | .other _ => .error .maskGenParameters

theorem resolve_eq (p : Rsa.Spec.Asn1.RsassaPssParams) : p.resolve =
    match (p.hashAlgorithm.getD Rsa.Spec.Asn1.sha1).resolve with
    | .error e => .error e
    | .ok hash => match maskHash (p.maskGenAlgorithm.getD Rsa.Spec.Asn1.mgf1SHA1) with
      | .error e => .error e
      | .ok mgf => saltTrailer p.saltLength p.trailerField hash mgf := by
  unfold Rsa.Spec.Asn1.RsassaPssParams.resolve
  cases (p.hashAlgorithm.getD Rsa.Spec.Asn1.sha1).resolve with
  | error e => rfl
  | ok hash =>
    generalize p.maskGenAlgorithm.getD Rsa.Spec.Asn1.mgf1SHA1 = m
    simp only [Bind.bind, Except.bind]
    unfold maskHash
    by_cases h : m.algorithm ≠ Rsa.Spec.Asn1.idMgf1
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    rw [ite_eq_right h, ite_eq_right h]
    have tail : ∀ mgf, (do
        let sLen := p.saltLength.getD Rsa.Spec.Asn1.defaultSaltLength
        if sLen < 0 then throw .saltLengthNegative
        if p.trailerField.getD Rsa.Spec.Asn1.trailerFieldBC ≠ Rsa.Spec.Asn1.trailerFieldBC then
          throw .trailerField
        pure ⟨hash, mgf, sLen.toNat⟩ :
          Except Rsa.Spec.X509.ParamsError Rsa.Spec.X509.PssParamsId) =
        saltTrailer p.saltLength p.trailerField hash mgf := by
      intro mgf
      unfold saltTrailer
      by_cases h1 : p.saltLength.getD 20 < 0
      · rw [ite_eq_left h1, show Rsa.Spec.Asn1.defaultSaltLength = 20 from rfl]
        simp only [h1, ite_true]; rfl
      rw [ite_eq_right h1, show Rsa.Spec.Asn1.defaultSaltLength = 20 from rfl,
        show Rsa.Spec.Asn1.trailerFieldBC = 1 from rfl]
      simp only [h1, ite_false]
      by_cases h2 : p.trailerField.getD 1 ≠ 1
      · rw [ite_eq_left h2]; simp only [h2, ne_eq, not_false_eq_true, ite_true]; rfl
      · rw [ite_eq_right h2]; simp only [h2, ite_false]; rfl
    cases m.parameters with
    | hashAlgorithm h =>
      cases hh : h.resolve with
      | error e => simp only [hh]
      | ok mgf => simp only [hh]; exact tail mgf
    | absent => rfl
    | other _ => rfl

/-- The Rust checks of the salt length and the trailer field, the same after every branch. -/
theorem salt_trailer_spec (p : asn1.RsassaPssParams) (hash mgf : hash_id.HashId) :
    (do
      let s ← lift (Array.to_slice asn1.DEFAULT_SALT_LENGTH)
      let salt_length ← lift (core.option.Option.unwrap_or p.salt_length s)
      let b ← asn1.Integer.is_negative salt_length
      if b then ok (core.result.Result.Err x509.ParamsError.SaltLengthNegative)
      else match p.trailer_field with
        | none => ok (core.result.Result.Ok
            ({ hash := hash, mgf_hash := mgf, salt_length := salt_length } : x509.PssParamsId))
        | some i =>
          let s1 ← lift (Array.to_slice asn1.TRAILER_FIELD_BC)
          let b1 ← asn1.Integer.equals i s1
          if b1 then ok (core.result.Result.Ok
            ({ hash := hash, mgf_hash := mgf, salt_length := salt_length } : x509.PssParamsId))
          else ok (core.result.Result.Err x509.ParamsError.TrailerField)) ⦃ r =>
      (∀ q, r = .Ok q → SaltOk q) ∧ exceptOf pssIdOf paramsErrorOf r =
        saltTrailer (pssParamsOf p).saltLength (pssParamsOf p).trailerField (idS hash) (idS mgf) ⦄ := by
  have h20 : intOf (Array.to_slice asn1.DEFAULT_SALT_LENGTH).val = 20 := by
    simp [asn1.DEFAULT_SALT_LENGTH, Array.make, Array.val_to_slice, intOf, osn]
  have h1 : intOf (Array.to_slice asn1.TRAILER_FIELD_BC).val = 1 := by
    simp [asn1.TRAILER_FIELD_BC, Array.make, Array.val_to_slice, intOf, osn]
  simp only [lift, bind_ok]
  have hs : intOf (core.option.Option.unwrap_or p.salt_length
      (Array.to_slice asn1.DEFAULT_SALT_LENGTH)).val = (pssParamsOf p).saltLength.getD 20 := by
    cases h : p.salt_length with
    | none => simp only [pssParamsOf, h, core.option.Option.unwrap_or, h20]; rfl
    | some x => simp [pssParamsOf, h, core.option.Option.unwrap_or]
  generalize core.option.Option.unwrap_or p.salt_length
    (Array.to_slice asn1.DEFAULT_SALT_LENGTH) = salt at hs ⊢
  unfold saltTrailer
  step with is_negative_spec salt as ⟨b, hb⟩
  rw [hs] at hb
  split
  · rename_i h
    have h' : (pssParamsOf p).saltLength.getD 20 < 0 := by simpa [hb] using h
    simp [WP.spec_ok, h', exceptOf, paramsErrorOf]
  rename_i h
  have h' : ¬ (pssParamsOf p).saltLength.getD 20 < 0 := by simpa [hb] using h
  rw [ite_eq_right h']
  have hok : 0 ≤ intOf salt.val := by rw [hs]; omega
  cases ht : p.trailer_field with
  | none =>
    simp only [WP.spec_ok]
    refine ⟨fun q hq => by cases hq; exact hok, ?_⟩
    simp [exceptOf, pssIdOf, pssParamsOf, ht, hs]
  | some t =>
    simp only
    step with equals_spec t _ as ⟨b1, hb1⟩
    rw [h1] at hb1
    have htr : (pssParamsOf p).trailerField.getD 1 = intOf t.val := by simp [pssParamsOf, ht]
    rw [htr]
    split
    · rename_i h2
      have h2' : intOf t.val = 1 := by simpa [hb1] using h2
      simp only [WP.spec_ok]
      refine ⟨fun q hq => by cases hq; exact hok, ?_⟩
      simp [exceptOf, pssIdOf, h2', hs]
    · rename_i h2
      have h2' : ¬ intOf t.val = 1 := by simpa [hb1] using h2
      simp [WP.spec_ok, exceptOf, paramsErrorOf, h2']

/-- `RSASSA-PSS-params` resolve as the specification's, with each `DEFAULT` filled in. -/
theorem pss_resolve_spec (p : asn1.RsassaPssParams) :
    x509.RsassaPssParams.resolve p ⦃ r => (∀ q, r = .Ok q → SaltOk q) ∧
      exceptOf pssIdOf paramsErrorOf r = (pssParamsOf p).resolve ⦄ := by
  have hd : Rsa.Spec.Asn1.sha1.resolve = .ok .sha1 := by rfl
  have hm : maskHash Rsa.Spec.Asn1.mgf1SHA1 = .ok .sha1 := by rfl
  have hmask : ∀ m hash, (do
      let r ← x509.MaskGenAlgorithm.resolve m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← lift (Array.to_slice asn1.DEFAULT_SALT_LENGTH)
        let salt_length ← lift (core.option.Option.unwrap_or p.salt_length s)
        let b ← asn1.Integer.is_negative salt_length
        if b then ok (core.result.Result.Err x509.ParamsError.SaltLengthNegative)
        else match p.trailer_field with
          | none => ok (core.result.Result.Ok
              ({ hash := hash, mgf_hash := val, salt_length := salt_length } : x509.PssParamsId))
          | some i =>
            let s1 ← lift (Array.to_slice asn1.TRAILER_FIELD_BC)
            let b1 ← asn1.Integer.equals i s1
            if b1 then ok (core.result.Result.Ok
              ({ hash := hash, mgf_hash := val, salt_length := salt_length } : x509.PssParamsId))
            else ok (core.result.Result.Err x509.ParamsError.TrailerField)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          x509.PssParamsId (core.convert.FromSame x509.ParamsError) residual) ⦃ r =>
      (∀ q, r = .Ok q → SaltOk q) ∧ exceptOf pssIdOf paramsErrorOf r =
        match maskHash (maskGenOf m) with
        | .error e => .error e
        | .ok mgf => saltTrailer (pssParamsOf p).saltLength (pssParamsOf p).trailerField
            (idS hash) mgf ⦄ := by
    intro m hash
    step with mask_gen_resolve_spec m as ⟨r, hr⟩
    rw [show maskHash (maskGenOf m) = _ from hr.symm]
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok, exceptOf]
    | Ok mgf =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, exceptOf]
      exact salt_trailer_spec p hash mgf
  unfold x509.RsassaPssParams.resolve
  rw [resolve_eq]
  cases hh : p.hash_algorithm with
  | none =>
    rw [show (pssParamsOf p).hashAlgorithm = none by simp [pssParamsOf, hh]]
    simp only [Option.getD_none, hd]
    cases hg : p.mask_gen_algorithm with
    | none =>
      rw [show (pssParamsOf p).maskGenAlgorithm = none by simp [pssParamsOf, hg]]
      simp only [Option.getD_none, hm]
      exact salt_trailer_spec p .Sha1 .Sha1
    | some m =>
      rw [show (pssParamsOf p).maskGenAlgorithm = some (maskGenOf m) by simp [pssParamsOf, hg]]
      simp only [Option.getD_some]
      exact hmask m .Sha1
  | some h =>
    rw [show (pssParamsOf p).hashAlgorithm = some (hashAlgOf h) by simp [pssParamsOf, hh]]
    simp only [Option.getD_some]
    step with hash_resolve_spec h as ⟨r, hr⟩
    rw [← hr]
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok, exceptOf]
    | Ok hash =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, exceptOf]
      cases hg : p.mask_gen_algorithm with
      | none =>
        rw [show (pssParamsOf p).maskGenAlgorithm = none by simp [pssParamsOf, hg]]
        simp only [Option.getD_none, hm]
        exact salt_trailer_spec p hash .Sha1
      | some m =>
        rw [show (pssParamsOf p).maskGenAlgorithm = some (maskGenOf m) by simp [pssParamsOf, hg]]
        simp only [Option.getD_some]
        exact hmask m hash

/-- `key_algorithm` is the specification's, and its options have a nonnegative salt length. -/
theorem key_algorithm_spec (a : asn1.AlgorithmIdentifier) :
    x509.key_algorithm a ⦃ r => (∀ k, r = .Ok k → KeySaltOk k) ∧
      exceptOf keyAlgOf algErrorOf r = Rsa.Spec.X509.keyAlgorithm (identifierOf a) ⦄ := by
  unfold x509.key_algorithm Rsa.Spec.X509.keyAlgorithm
  simp only [lift, bind_ok, is_rsaEncryption, is_idRsassaPss, decide_eq_true_eq, identifierOf]
  by_cases h1 : oidOf a.algorithm.val = Rsa.Spec.Asn1.rsaEncryption
  · simp only [h1, ite_true]
    cases a.parameters <;> simp [WP.spec_ok, exceptOf, keyAlgOf, algErrorOf, algParamsOf,
      KeySaltOk] <;> rfl
  simp only [h1, ite_false]
  by_cases h2 : oidOf a.algorithm.val = Rsa.Spec.Asn1.idRsassaPss
  · simp only [h2, ite_true]
    cases a.parameters with
    | RsassaPss p =>
      simp only [algParamsOf]
      step with pss_resolve_spec p as ⟨r, hs, hr⟩
      rw [← hr]
      cases r with
      | Ok q =>
        simp only [WP.spec_ok]
        refine ⟨fun k hk => ?_, rfl⟩
        cases hk; intro q' hq'; cases hq'; exact hs q rfl
      | Err e => simp [WP.spec_ok, exceptOf, algErrorOf]; rfl
    | _ => simp [WP.spec_ok, exceptOf, keyAlgOf, algErrorOf, algParamsOf, KeySaltOk]; rfl
  · simp [h2, WP.spec_ok, exceptOf, algErrorOf]; rfl

/-- `signature_algorithm` is the specification's, and its options have a nonnegative salt length. -/
theorem signature_algorithm_spec (a : asn1.AlgorithmIdentifier) :
    x509.signature_algorithm a ⦃ r => (∀ s, r = .Ok s → SigSaltOk s) ∧
      exceptOf sigAlgOf algErrorOf r = Rsa.Spec.X509.signatureAlgorithm (identifierOf a) ⦄ := by
  unfold x509.signature_algorithm Rsa.Spec.X509.signatureAlgorithm
  simp only [lift, bind_ok, is_idRsassaPss, decide_eq_true_eq, identifierOf]
  by_cases h2 : oidOf a.algorithm.val = Rsa.Spec.Asn1.idRsassaPss
  · simp only [h2, ite_true]
    cases a.parameters with
    | RsassaPss p =>
      simp only [algParamsOf]
      step with pss_resolve_spec p as ⟨r, hs, hr⟩
      rw [← hr]
      cases r with
      | Ok q =>
        simp only [WP.spec_ok]
        refine ⟨fun k hk => ?_, rfl⟩
        cases hk; exact hs q rfl
      | Err e => simp [WP.spec_ok, exceptOf, algErrorOf]; rfl
    | _ => simp [WP.spec_ok, exceptOf, algErrorOf, algParamsOf]; rfl
  · simp only [h2, ite_false]
    step with pkcs1v15_hash_of_spec a.algorithm as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none => simp [WP.spec_ok, exceptOf, algErrorOf]; rfl
    | some q =>
      obtain ⟨h, absent⟩ := q
      cases a.parameters <;> cases absent <;>
        simp [WP.spec_ok, exceptOf, sigAlgOf, algErrorOf, algParamsOf, SigSaltOk] <;> rfl

theorem idS_inj (a b : hash_id.HashId) : idS a = idS b ↔ a = b := by
  cases a <;> cases b <;> simp [idS]

theorem hash_ne (a b : hash_id.HashId) : core.cmp.PartialEq.ne.trait_default
    hash_id.HashId.Insts.CoreCmpPartialEqHashId a b = ok (decide (idS a ≠ idS b)) := by
  cases a <;> cases b <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      hash_id.HashId.Insts.CoreCmpPartialEqHashId.eq,
      hash_id.HashId.read_discriminant, idS]

/-- `signature_allowed` is RFC 4055 section 3.3's check, for options `resolve` gives. -/
theorem signature_allowed_spec (key : x509.KeyAlgorithm) (sig : x509.SignatureAlgorithm)
    (hk : KeySaltOk key) (hs : SigSaltOk sig) :
    x509.signature_allowed key sig ⦃ r => exceptOf id useErrorOf r =
      Rsa.Spec.X509.signatureAllowed (keyAlgOf key) (sigAlgOf sig) ⦄ := by
  unfold x509.signature_allowed
  cases key with
  | RsaEncryption => simp [WP.spec_ok, exceptOf, keyAlgOf, Rsa.Spec.X509.signatureAllowed]; rfl
  | RsassaPss o =>
    cases sig with
    | Pkcs1v15 h =>
      cases o <;> simp [WP.spec_ok, exceptOf, keyAlgOf, sigAlgOf, useErrorOf,
        Rsa.Spec.X509.signatureAllowed] <;> rfl
    | Pss s =>
      cases o with
      | none =>
        simp [WP.spec_ok, exceptOf, keyAlgOf, sigAlgOf, Rsa.Spec.X509.signatureAllowed]; rfl
      | some k =>
        have hk' : 0 ≤ intOf k.salt_length.val := hk k rfl
        have hs' : 0 ≤ intOf s.salt_length.val := hs
        simp only [hash_ne, bind_ok, keyAlgOf, sigAlgOf, Option.map_some,
          Rsa.Spec.X509.signatureAllowed, pssIdOf, decide_eq_true_eq]
        by_cases h1 : idS s.hash ≠ idS k.hash
        · simp [h1, WP.spec_ok, exceptOf, useErrorOf]; rfl
        by_cases h2 : idS s.mgf_hash ≠ idS k.mgf_hash
        · simp [h1, h2, WP.spec_ok, exceptOf, useErrorOf]; rfl
        simp only [h1, h2, ite_false]
        step with integer_less_than_spec s.salt_length k.salt_length hs' hk' as ⟨b, hb⟩
        by_cases h3 : intOf s.salt_length.val < intOf k.salt_length.val
        · have h3' : (intOf s.salt_length.val).toNat < (intOf k.salt_length.val).toNat := by omega
          simp [hb, h3, h3', WP.spec_ok, exceptOf, useErrorOf]; rfl
        · have h3' : ¬ (intOf s.salt_length.val).toNat < (intOf k.salt_length.val).toNat := by omega
          simp only [hb, h3, h3', decide_false, Bool.false_eq_true, ite_false, WP.spec_ok,
            exceptOf]; rfl

/-! ## Verification under an identified algorithm -/

theorem checkSpec_min (hLen sLen emLen zeroBits last first : Nat) (he : emLen ≤ 1024) :
    checkSpec hLen (min sLen Usize.max) emLen zeroBits last first =
      checkSpec hLen sLen emLen zeroBits last first ∧
    (Usize.max < sLen → checkSpec hLen sLen emLen zeroBits last first = .error .emLenTooShort) := by
  have hu := usize_max_ge
  have big : ∀ s, 1024 ≤ s → checkSpec hLen s emLen zeroBits last first = .error .emLenTooShort := by
    intro s hs
    unfold checkSpec
    rw [ite_eq_left (by omega)]
  by_cases h : sLen ≤ Usize.max
  · rw [Nat.min_eq_left h]
    exact ⟨rfl, fun hc => absurd hc (by omega)⟩
  · rw [Nat.min_eq_right (by omega), big _ (by omega), big _ (by omega)]
    exact ⟨rfl, fun _ => rfl⟩

/-- A salt length cut to `usize::MAX` is refused as the whole one is. -/
theorem emsaPssVerify_min (h mh : Rsa.Spec.Hash) (sLen : Nat) (M EM : ByteArray) (emBits : Nat)
    (he : (emBits + 7) / 8 ≤ 1024) :
    Rsa.Spec.emsaPssVerify ⟨h, mh, min sLen Usize.max⟩ M EM emBits =
      Rsa.Spec.emsaPssVerify ⟨h, mh, sLen⟩ M EM emBits := by
  by_cases hs : sLen ≤ Usize.max
  · rw [Nat.min_eq_left hs]
  rw [emsaPssVerify_eq, emsaPssVerify_eq]
  simp only [(checkSpec_min _ sLen _ _ _ _ he).1, (checkSpec_min _ sLen _ _ _ _ he).2 (by omega)]

theorem rsassaPssVerify_min (h mh : Rsa.Spec.Hash) (sLen : Nat) (K : Rsa.Spec.PublicKey)
    (M S : ByteArray) (hK : K.check = .ok ()) (hb : S.size = K.k → K.modBits ≤ 8192) :
    Rsa.Spec.rsassaPssVerify ⟨h, mh, min sLen Usize.max⟩ K M S =
      Rsa.Spec.rsassaPssVerify ⟨h, mh, sLen⟩ K M S := by
  rw [rsassaPssVerify_eq _ _ _ _ hK, rsassaPssVerify_eq _ _ _ _ hK]
  by_cases h1 : S.size ≠ K.k
  · rw [ite_eq_left h1, ite_eq_left h1]
  have hb' := hb (by simpa using h1)
  have : ∀ EM, Rsa.Spec.emsaPssVerify ⟨h, mh, min sLen Usize.max⟩ M EM (K.modBits - 1) =
      Rsa.Spec.emsaPssVerify ⟨h, mh, sLen⟩ M EM (K.modBits - 1) :=
    fun EM => emsaPssVerify_min h mh sLen M EM _ (by omega)
  simp only [this]

/-- The specification's operation for an algorithm: none when the provider lacks a hash. -/
def verifySpec (hashOf : Rsa.Spec.HashId → Option Rsa.Spec.Hash) (K : Rsa.Spec.PublicKey)
    (M S : ByteArray) : Rsa.Spec.X509.SignatureAlgorithm → Option (Except Rsa.Spec.Refusal Unit)
  | .pss p => (p.toParams hashOf).map (Rsa.Spec.rsassaPssVerify · K M S)
  | .pkcs1v15 h => (hashOf h).map (Rsa.Spec.rsassaPkcs1v15Verify · K M S)

/-- `SignatureAlgorithm::verify` is the operation of the algorithm, for options `resolve` gives. -/
theorem signature_verify_spec {H : Type} {inst : hash_id.Hashes H} {hashes : H}
    {hashOf : Rsa.Spec.HashId → Option Rsa.Spec.Hash} (law : Lawful inst hashes hashOf)
    (alg : x509.SignatureAlgorithm) (ha : SigSaltOk alg) (key : public_key.PublicKey)
    (hv : ValidKey key) (message signature : Slice Std.U8) :
    x509.SignatureAlgorithm.verify inst alg hashes key message signature ⦃ r =>
      match verifySpec hashOf (keyOf key) (oct message.val) (oct signature.val) (sigAlgOf alg) with
      | none => r = .Err .UnsupportedHash
      | some v =>
        if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then r = .Err .ModulusTooLarge
        else resultOf r = some v ⦄ := by
  unfold x509.SignatureAlgorithm.verify
  cases alg with
  | Pkcs1v15 h =>
    apply WP.spec_mono (verify_pkcs1v15_spec law h key hv message signature)
    intro r hr
    simp only [verifySpec, sigAlgOf]
    cases hh : hashOf (idS h) with
    | none => rw [hh] at hr; simpa using hr
    | some f => rw [hh] at hr; simpa using hr
  | Pss p =>
    have ha' : 0 ≤ intOf p.salt_length.val := ha
    simp only [verifySpec, sigAlgOf, pssIdOf, Rsa.Spec.X509.PssParamsId.toParams,
      x509.PssParamsId.to_params, law.supports, bind_ok]
    cases h1 : hashOf (idS p.hash) with
    | none => simp [WP.spec_ok]
    | some h =>
    cases h2 : hashOf (idS p.mgf_hash) with
    | none => simp [WP.spec_ok]
    | some mh =>
    simp only [Option.isSome_some, ite_true]
    step with to_usize_saturating_spec p.salt_length ha' as ⟨n, hn⟩
    apply WP.spec_mono (verify_pss_spec law ⟨p.hash, p.mgf_hash, n⟩ key hv message signature)
    intro r hr
    simp only [h1, h2, paramsOf, hn] at hr
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
    split
    · rename_i hc; rw [ite_eq_left hc] at hr; exact hr
    · rename_i hc
      rw [ite_eq_right hc] at hr
      rw [hr, rsassaPssVerify_min h mh _ _ _ _ hv.check]
      intro hs
      rw [size_oct] at hs
      by_contra hb
      exact hc ⟨hs, by omega⟩

/-- Headline: a signature's algorithm identifier, a key's identifier and the key's octets give the
specification's verdict with no hypothesis. `signature_algorithm` and `key_algorithm` are RFC
4055's, the options they resolve pass `signature_allowed`'s section 3.3 check exactly when the
specification's do, and `verify` with the crate's `Sha2` is the named operation. -/
theorem certificate_verify_correct (n e : Slice Std.U8) (sigId keyId : asn1.AlgorithmIdentifier) :
    x509.signature_algorithm sigId ⦃ s => x509.key_algorithm keyId ⦃ a =>
      exceptOf sigAlgOf algErrorOf s = Rsa.Spec.X509.signatureAlgorithm (identifierOf sigId) ∧
      exceptOf keyAlgOf algErrorOf a = Rsa.Spec.X509.keyAlgorithm (identifierOf keyId) ∧
      (∀ alg ka, s = .Ok alg → a = .Ok ka → x509.signature_allowed ka alg ⦃ r =>
        exceptOf id useErrorOf r =
          Rsa.Spec.X509.signatureAllowed (keyAlgOf ka) (sigAlgOf alg) ⦄) ∧
      (∀ alg, s = .Ok alg → public_key.PublicKey.new n e ⦃ k => ∀ key, k = .Ok key →
        ∀ message signature : Slice Std.U8,
          x509.SignatureAlgorithm.verify hash_id.Sha2.Insts.Rsa_verifyHash_idHashes alg () key
            message signature ⦃ r =>
              match verifySpec Rsa.Spec.HashId.hash? (octKey n e) (oct message.val)
                (oct signature.val) (sigAlgOf alg) with
              | none => r = .Err .UnsupportedHash
              | some v =>
                if signature.length = (octKey n e).k ∧ 8192 < (octKey n e).modBits then
                  r = .Err .ModulusTooLarge
                else resultOf r = some v ⦄ ⦄) ⦄ ⦄ := by
  apply WP.spec_mono (signature_algorithm_spec sigId)
  rintro s ⟨hs, hs'⟩
  apply WP.spec_mono (key_algorithm_spec keyId)
  rintro a ⟨ha, ha'⟩
  refine ⟨hs', ha', fun alg ka h1 h2 => signature_allowed_spec ka alg (ha ka h2) (hs alg h1), ?_⟩
  intro alg h1
  apply WP.spec_mono (new_spec n e)
  rintro k hk key rfl message signature
  obtain ⟨hv, hk⟩ := hk
  rw [octKey_eq, ← hk]
  exact signature_verify_spec (sha2_lawful ()) alg (hs alg h1) key hv message signature

end RsaVerify
