/-
`src/verify.rs` against RFC 8017 sections 8.1.2 and 8.2.2: `verify_pss` is RSASSA-PSS-VERIFY,
`verify_pkcs1v15` is RSASSA-PKCS1-V1_5-VERIFY, and `verify_pkcs1v15_unprefixed` is that
verification with the unprefixed encoding, refusal by refusal, for every message and signature.
-/
import RsaVerify.Proofs.Pss

open Aeneas Aeneas.Std Result
open rsa_verify

namespace RsaVerify

/-- The specification's step for a Rust one. -/
def stepOf : pss.Inconsistent → Rsa.Spec.Inconsistent
  | .MessageTooLong => .messageTooLong
  | .EmLenTooShort => .emLenTooShort
  | .Trailer => .trailer
  | .MaskedDbTopBits => .maskedDbTopBits
  | .MaskTooLong => .maskTooLong
  | .PaddingNonzero => .paddingNonzero
  | .Separator => .separator
  | .HashMismatch => .hashMismatch

theorem stepOf_stepS (e : Rsa.Spec.Inconsistent) : stepOf (stepS e) = e := by cases e <;> rfl

/-- The specification's refusal for a Rust one; `none` for the two RFC 8017 doesn't have. -/
def refusalOf : verify.Refusal → Option Rsa.Spec.Refusal
  | .UnsupportedHash => none
  | .SignatureLength => some .signatureLength
  | .ModulusTooLarge => none
  | .RepresentativeOutOfRange => some .representativeOutOfRange
  | .IntegerTooLarge => some .integerTooLarge
  | .Inconsistent i => some (.inconsistent (stepOf i))
  | .MessageTooLong => some .messageTooLong
  | .ModulusTooShort => some .modulusTooShort
  | .EncodingMismatch => some .encodingMismatch

/-- The specification's result for a Rust one; `none` for a refusal RFC 8017 doesn't have. -/
def resultOf : core.result.Result Unit verify.Refusal → Option (Except Rsa.Spec.Refusal Unit)
  | .Ok () => some (.ok ())
  | .Err e => (refusalOf e).map .error

/-- `Refusal::output` is the specification's output for the refusal. -/
theorem output_spec (x : verify.Refusal) (y : Rsa.Spec.Refusal) (h : refusalOf x = some y) :
    verify.Refusal.output x ⦃ o => o = match y.output with
      | .validSignature => .ValidSignature
      | .invalidSignature => .InvalidSignature
      | .messageTooLong => .MessageTooLong
      | .modulusTooShort => .ModulusTooShort ⦄ := by
  cases x <;> simp only [refusalOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [verify.Refusal.output, Rsa.Spec.Refusal.output, WP.spec_ok]

/-- Steps 1 to 2b: the length check, the library's modulus limit, and RSAVP1. -/
theorem representative_spec (key : public_key.PublicKey) (hv : ValidKey key)
    (signature : Slice Std.U8) (buffer : Array Std.U8 1024#usize) :
    verify.representative key signature buffer ⦃ r _ =>
      if signature.length ≠ key.n.length then r = .Err .SignatureLength
      else if 1024 < key.n.length then r = .Err .ModulusTooLarge
      else match Rsa.Spec.representative (keyOf key) (oct signature.val) with
        | .error e => e = .representativeOutOfRange ∧ r = .Err .RepresentativeOutOfRange
        | .ok m => ∃ s, r = .Ok s ∧ s.length = key.n.length ∧ osn s.val = m ⦄ := by
  obtain ⟨hpos, hk, _⟩ := key_sizes key hv
  unfold verify.representative
  step with modulus_len_spec key hv as ⟨k, hkv⟩
  rw [hk] at hkv
  have hkl : k.val = key.n.length := hkv
  have hsl : signature.len.val = signature.length := by simp
  split
  · rename_i h
    have : signature.length ≠ key.n.length := by
      intro hc
      have : signature.len = k := UScalar.eq_of_val_eq (by omega)
      simp [this] at h
    simp [this, WP.spec_ok]
  rename_i h
  have h1 : signature.length = key.n.length := by
    have : signature.len.val = k.val := by simpa using h
    rw [← hsl, this, hkl]
  rw [max_octets_eq]
  simp only [bind_ok, h1, ne_eq, not_true_eq_false, ite_false]
  split
  · rename_i h2
    have : 1024 < key.n.length := by rw [← hkl]; scalar_tac
    simp [this, WP.spec_ok]
  rename_i h2
  have h2' : ¬ 1024 < key.n.length := by rw [← hkl]; scalar_tac
  simp only [h2', ite_false]
  step as ⟨m, back, hm, hml, hback⟩
  step with rsavp1_spec key signature m hv (by omega) h1 (by rw [hml]; exact hkl) as ⟨r, m1, hr⟩
  rw [Rsa.Spec.representative, os2ip_oct]
  cases r with
  | Err x =>
    have hr' : Rsa.Spec.rsavp1 (keyOf key) (osn signature.val) = none := hr
    simp [hr', core.result.Result.map_err,
      verify.representative.closure.Insts.CoreOpsFunctionFnOnceTupleOutOfRangeRefusal.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  | Ok x =>
    obtain ⟨hl, hr'⟩ : m1.length = m.length ∧
      Rsa.Spec.rsavp1 (keyOf key) (osn signature.val) = some (osn m1.val) := hr
    simp [hr', core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]
    exact hl.trans (hml.trans hkl)

/-! ## The specification's two operations as nested conditionals -/

theorem rsassaPssVerify_eq (P : Rsa.Spec.PssParams) (K : Rsa.Spec.PublicKey) (M S : ByteArray)
    (hK : K.check = .ok ()) : Rsa.Spec.rsassaPssVerify P K M S =
      if S.size ≠ K.k then .error .signatureLength
      else match Rsa.Spec.representative K S with
        | .error e => .error e
        | .ok m => match Rsa.Spec.i2osp m ((K.modBits - 1 + 7) / 8) with
          | none => .error .integerTooLarge
          | some EM => (Rsa.Spec.emsaPssVerify P M EM (K.modBits - 1)).mapError .inconsistent := by
  unfold Rsa.Spec.rsassaPssVerify
  rw [hK]
  by_cases h1 : S.size ≠ K.k
  · rw [ite_eq_left h1]
    simp only [h1, ne_eq, not_false_eq_true, ite_true]
    rfl
  rw [ite_eq_right h1]
  simp only [h1, ite_false]
  cases Rsa.Spec.representative K S with
  | error e => rfl
  | ok m =>
    cases hm : Rsa.Spec.i2osp m ((K.modBits - 1 + 7) / 8) with
    | none => simp only [Except.mapError, Bind.bind, Except.bind, hm]; rfl
    | some EM => simp only [Except.mapError, Bind.bind, Except.bind, hm]

theorem rsassaPkcs1v15Verify_eq (H : Rsa.Spec.Hash) (K : Rsa.Spec.PublicKey) (M S : ByteArray)
    (hK : K.check = .ok ()) : Rsa.Spec.rsassaPkcs1v15Verify H K M S =
      if S.size ≠ K.k then .error .signatureLength
      else match Rsa.Spec.representative K S with
        | .error e => .error e
        | .ok m => match Rsa.Spec.i2osp m K.k with
          | none => .error .integerTooLarge
          | some EM => match Rsa.Spec.emsaPkcs1v15Encode H M K.k with
            | .error .messageTooLong => .error .messageTooLong
            | .error .emLenTooShort => .error .modulusTooShort
            | .ok EM' => if EM.data == EM'.data then .ok () else .error .encodingMismatch := by
  unfold Rsa.Spec.rsassaPkcs1v15Verify
  rw [hK]
  by_cases h1 : S.size ≠ K.k
  · rw [ite_eq_left h1]
    simp only [h1, ne_eq, not_false_eq_true, ite_true]
    rfl
  rw [ite_eq_right h1]
  simp only [h1, ite_false]
  cases Rsa.Spec.representative K S with
  | error e => rfl
  | ok m =>
    cases hm : Rsa.Spec.i2osp m K.k with
    | none => simp only [Except.mapError, Bind.bind, Except.bind, hm]; rfl
    | some EM =>
      simp only [Except.mapError, Bind.bind, Except.bind, hm]
      cases Rsa.Spec.emsaPkcs1v15Encode H M K.k with
      | error e => cases e <;> rfl
      | ok EM' =>
        by_cases hq : (EM.data == EM'.data) = true
        · simp only [hq, ite_true]; rfl
        · simp only [hq]; rfl

theorem modBits_ge (K : Rsa.Spec.PublicKey) (hK : K.check = .ok ()) : 2 < K.modBits := by
  obtain ⟨h1, h2, h3, _⟩ := (check_ok_iff K).mp hK
  rw [Rsa.Spec.PublicKey.modBits, Rsa.Spec.bitLength, ite_eq_right (by omega)]
  have : 2 ≤ Nat.log2 K.n := (Nat.le_log2 (by omega)).mpr (by omega)
  omega

section
variable {H : Type} {inst : hash_id.Hashes H} {hashes : H}
  {hashOf : Rsa.Spec.HashId → Option Rsa.Spec.Hash}

/-- What `verify_pkcs1v15` returns: `UnsupportedHash` without the hash, `ModulusTooLarge` above
8,192 bits once the length check passes, and otherwise the specification's result. -/
theorem verify_pkcs1v15_spec (law : Lawful inst hashes hashOf) (id : hash_id.HashId)
    (key : public_key.PublicKey) (hv : ValidKey key) (message signature : Slice Std.U8) :
    verify.verify_pkcs1v15 inst hashes id key message signature ⦃ r =>
      match hashOf (idS id) with
      | none => r = .Err .UnsupportedHash
      | some h =>
        if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then r = .Err .ModulusTooLarge
        else resultOf r = some (Rsa.Spec.rsassaPkcs1v15Verify h (keyOf key) (oct message.val)
          (oct signature.val)) ⦄ := by
  obtain ⟨hpos, hk, hbits⟩ := key_sizes key hv
  have hz := (leading_zeros_u8 _ (hv.n_trimmed hpos)).1
  have hbig : 8192 < (keyOf key).modBits ↔ 1024 < key.n.length := by
    simp only [Slice.length]; omega
  unfold verify.verify_pkcs1v15
  rw [law.supports, bind_ok]
  cases hh : hashOf (idS id) with
  | none => simp [WP.spec_ok]
  | some h =>
  simp only [Option.isSome_some, ite_true]
  step with representative_spec key hv signature _ as ⟨r, b, hr⟩
  rw [rsassaPkcs1v15Verify_eq h _ _ _ hv.check]
  simp only [hbig, hk, size_oct]
  have hsl : signature.length = signature.val.length := rfl
  have hnl : key.n.length = key.n.val.length := rfl
  by_cases h1 : signature.length ≠ key.n.length
  · simp only [h1, ite_true, ne_eq, not_false_eq_true] at hr
    have h1' : ¬ signature.val.length = key.n.val.length := h1
    simp [hr, h1', core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, resultOf, refusalOf]
  have h1' : signature.val.length = key.n.val.length := by simpa using h1
  simp only [h1, ite_false] at hr
  by_cases h2 : 1024 < key.n.length
  · simp only [h2, ite_true] at hr
    simp [hr, h1', h2, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  simp only [h2, ite_false] at hr
  simp only [hsl, h1', h2, and_false, ite_false, ne_eq, not_true_eq_false]
  cases hm : Rsa.Spec.representative (keyOf key) (oct signature.val) with
  | error e =>
    rw [hm] at hr
    obtain ⟨rfl, hr⟩ := hr
    simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, resultOf, refusalOf]
  | ok m =>
  rw [hm] at hr
  obtain ⟨em, rfl, hel, hem⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hel' : em.val.length = key.n.val.length := hel
  rw [← hem, ← hel', i2osp_oct]
  step with emsa_pkcs1v15_matches_spec law id h hh message em as ⟨r1, hr1⟩
  unfold MatchesPost at hr1
  rw [show em.length = em.val.length from rfl] at hr1
  cases he : Rsa.Spec.emsaPkcs1v15Encode h (oct message.val) em.val.length with
  | error e =>
    rw [he] at hr1
    cases e <;> simp only at hr1 <;> simp [hr1, WP.spec_ok, resultOf, refusalOf]
  | ok EM' =>
    rw [he] at hr1
    simp only at hr1
    have hd : ((oct em.val).data == EM'.data) = decide (oct em.val = EM') := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h => ByteArray.ext h, fun h => by rw [h]⟩
    simp only [hr1, hd]
    by_cases hq : oct em.val = EM'
    · simp [hq, WP.spec_ok, resultOf]
    · simp [hq, WP.spec_ok, resultOf, refusalOf]

/-- The specification's options for the Rust ones. -/
def paramsOf (h mh : Rsa.Spec.Hash) (params : pss.PssParams) : Rsa.Spec.PssParams :=
  ⟨h, mh, params.salt_len.val⟩

theorem resultOf_resS (e : Except Rsa.Spec.Inconsistent Unit) :
    (match resS e with
      | .Ok () => some (.ok ())
      | .Err i => some (.error (.inconsistent (stepOf i))) : Option (Except Rsa.Spec.Refusal Unit)) =
      some (e.mapError .inconsistent) := by
  cases e with
  | error i => simp [resS, stepOf_stepS, Except.mapError]
  | ok u => rfl

/-- What `verify_pss` returns: `UnsupportedHash` without either hash, `ModulusTooLarge` above
8,192 bits once the length check passes, and otherwise the specification's result. -/
theorem verify_pss_spec (law : Lawful inst hashes hashOf) (params : pss.PssParams)
    (key : public_key.PublicKey) (hv : ValidKey key) (message signature : Slice Std.U8) :
    verify.verify_pss inst hashes params key message signature ⦃ r =>
      match hashOf (idS params.hash), hashOf (idS params.mgf_hash) with
      | some h, some mh =>
        if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then r = .Err .ModulusTooLarge
        else resultOf r = some (Rsa.Spec.rsassaPssVerify (paramsOf h mh params) (keyOf key)
          (oct message.val) (oct signature.val))
      | _, _ => r = .Err .UnsupportedHash ⦄ := by
  have hum := usize_max_ge
  obtain ⟨hpos, hk, hbits⟩ := key_sizes key hv
  have hz := (leading_zeros_u8 _ (hv.n_trimmed hpos)).1
  have hbig : 8192 < (keyOf key).modBits ↔ 1024 < key.n.length := by
    simp only [Slice.length]; omega
  have hge := modBits_ge _ hv.check
  unfold verify.verify_pss
  rw [law.supports, bind_ok, law.supports]
  cases hh : hashOf (idS params.hash) with
  | none => simp [WP.spec_ok]
  | some h =>
  cases hmh : hashOf (idS params.mgf_hash) with
  | none => simp [WP.spec_ok]
  | some mh =>
  simp only [Option.isSome_some, ite_true, bind_ok]
  step with representative_spec key hv signature _ as ⟨r, b, hr⟩
  rw [rsassaPssVerify_eq _ _ _ _ hv.check]
  simp only [hbig, hk, size_oct]
  have hsl : signature.length = signature.val.length := rfl
  have hnl : key.n.length = key.n.val.length := rfl
  by_cases h1 : signature.length ≠ key.n.length
  · simp only [h1, ite_true, ne_eq, not_false_eq_true] at hr
    have h1' : ¬ signature.val.length = key.n.val.length := h1
    simp [hr, h1', core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, resultOf, refusalOf]
  have h1' : signature.val.length = key.n.val.length := by simpa using h1
  simp only [h1, ite_false] at hr
  by_cases h2 : 1024 < key.n.length
  · simp only [h2, ite_true] at hr
    simp [hr, h1', h2, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  simp only [h2, ite_false] at hr
  simp only [hsl, h1', h2, and_false, ite_false, ne_eq, not_true_eq_false]
  cases hm : Rsa.Spec.representative (keyOf key) (oct signature.val) with
  | error e =>
    rw [hm] at hr
    obtain ⟨rfl, hr⟩ := hr
    simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, resultOf, refusalOf]
  | ok m =>
  rw [hm] at hr
  obtain ⟨v, rfl, hvl, hvm⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hvl' : v.val.length = key.n.val.length := hvl
  step with modulus_bits_spec key hv (by omega) as ⟨i, hi⟩
  step as ⟨em_bits, hemb⟩
  step as ⟨em_len, heml⟩
  have hemb' : em_bits.val = (keyOf key).modBits - 1 := by rw [hemb, hi]
  have heml' : em_len.val = ((keyOf key).modBits - 1 + 7) / 8 := by
    rw [heml, Nat.ceilDiv_eq_add_pred_div, hemb']; simp
  have hlo : v.val.length ≤ em_len.val + 1 := by omega
  have hhi : em_len.val ≤ v.val.length := by omega
  have hvlen : v.len.val = v.val.length := by simp
  step as ⟨skipped, hsk⟩
  have hsk' : skipped.val = v.val.length - em_len.val := by rw [hsk, hvlen]
  rw [← hemb'] at heml' ⊢
  rw [← heml', ← hvm]
  have hs1 : skipped ≤ 1#usize := by scalar_tac
  simp only [hs1, massert, ite_true, bind_ok]
  -- Steps 3 and 4, on the `emLen` octets left after the skipped one.
  have tail : osn v.val = osn (v.val.drop skipped.val) →
      (do
        let s ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v { start := skipped }
        let r1 ← pss.emsa_pss_verify inst hashes params message s em_bits
        core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleInconsistentRefusal r1
          (verify.Refusal.Inconsistent.constructor)) ⦃ r =>
        resultOf r = some (match Rsa.Spec.i2osp (osn v.val) em_len.val with
          | none => .error .integerTooLarge
          | some EM => (Rsa.Spec.emsaPssVerify (paramsOf h mh params) (oct message.val) EM
              em_bits.val).mapError .inconsistent) ⦄ := by
    intro ho
    step as ⟨s, hs, _⟩
    have hs' : s.val = v.val.drop skipped.val := hs
    have hsl : s.val.length = em_len.val := by rw [hs', List.length_drop]; omega
    step with emsa_pss_verify_spec law params h mh hh hmh message s em_bits
      (by simp only [Slice.length]; omega) (by simp only [Slice.length]; omega) (by omega)
      as ⟨r1, hr1⟩
    rw [ho, ← hs', ← hsl, i2osp_oct]
    have hp := resultOf_resS (Rsa.Spec.emsaPssVerify (paramsOf h mh params) (oct message.val)
      (oct s.val) em_bits.val)
    simp only
    have hr1' : resS (Rsa.Spec.emsaPssVerify (paramsOf h mh params) (oct message.val)
      (oct s.val) em_bits.val) = r1 := hr1.symm
    rw [← hp, hr1']
    cases r1 <;> simp [core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleInconsistentRefusal.call_once,
      verify.Refusal.Inconsistent.constructor, WP.spec_ok, resultOf, refusalOf]
  by_cases h3 : skipped = 1#usize
  · simp only [h3, ite_true] at tail ⊢
    have h3' : skipped.val = 1 := by rw [h3]; rfl
    step as ⟨x, hx⟩
    have hcons : v.val = x :: v.val.drop 1 := by
      rw [hx]
      simpa using (List.drop_eq_getElem_cons (l := v.val) (i := 0) (by omega))
    have hosn : osn v.val = x.val * 256 ^ em_len.val + osn (v.val.drop 1) := by
      conv_lhs => rw [hcons]
      rw [osn, List.length_drop, show v.val.length - 1 = em_len.val by omega]
    split
    · rename_i h4
      have h4' : x.val ≠ 0 := by simpa using h4
      have := Nat.le_mul_of_pos_left (256 ^ em_len.val) (Nat.pos_of_ne_zero h4')
      rw [i2osp_none _ _ (by omega)]
      simp [WP.spec_ok, resultOf, refusalOf]
    · rename_i h4
      have h4' : x.val = 0 := by simpa using h4
      exact tail (by rw [hosn, h4', Nat.zero_mul, Nat.zero_add]; rfl)
  · simp only [h3, ite_false]
    have h3' : skipped.val = 0 := by scalar_tac
    exact tail (by rw [h3', List.drop_zero])

end

/-! ## From the octets of the key, with `Sha2` -/

/-- The specification's key for a modulus and an exponent as octets. -/
def octKey (n e : Slice Std.U8) : Rsa.Spec.PublicKey :=
  ⟨Rsa.Spec.os2ip (oct n.val), Rsa.Spec.os2ip (oct e.val)⟩

theorem octKey_eq (n e : Slice Std.U8) : octKey n e = ⟨osn n.val, osn e.val⟩ := by
  rw [octKey, os2ip_oct, os2ip_oct]

theorem pkcs1v15_invalid_key (H : Rsa.Spec.Hash) (K : Rsa.Spec.PublicKey) (M S : ByteArray)
    (x : Rsa.Spec.KeyError) (h : K.check = .error x) :
    Rsa.Spec.rsassaPkcs1v15Verify H K M S = .error (.invalidKey x) := by
  unfold Rsa.Spec.rsassaPkcs1v15Verify; rw [h]; rfl

theorem pss_invalid_key (P : Rsa.Spec.PssParams) (K : Rsa.Spec.PublicKey) (M S : ByteArray)
    (x : Rsa.Spec.KeyError) (h : K.check = .error x) :
    Rsa.Spec.rsassaPssVerify P K M S = .error (.invalidKey x) := by
  unfold Rsa.Spec.rsassaPssVerify; rw [h]; rfl

/-- Headline: `PublicKey::new` then `verify_pkcs1v15` with the crate's `Sha2` is
RSASSA-PKCS1-V1_5-VERIFY on the octets given, for every key, hash, message and signature. The
library's two own refusals are stated exactly: SHA-1, which `Sha2` doesn't compute, and a modulus
above 8,192 bits with a signature of its length. -/
theorem verify_pkcs1v15_correct (n e : Slice Std.U8) :
    public_key.PublicKey.new n e ⦃ k => match k with
      | .Err x => ∀ H M S, Rsa.Spec.rsassaPkcs1v15Verify H (octKey n e) M S =
          .error (.invalidKey (keyError x))
      | .Ok key => ∀ (sha2 : hash_id.Sha2) (id : hash_id.HashId) (message signature : Slice Std.U8),
          verify.verify_pkcs1v15 hash_id.Sha2.Insts.Rsa_verifyHash_idHashes sha2 id key message
            signature ⦃ r =>
              match (idS id).hash? with
              | none => id = .Sha1 ∧ r = .Err .UnsupportedHash
              | some h =>
                if signature.length = (octKey n e).k ∧ 8192 < (octKey n e).modBits then
                  r = .Err .ModulusTooLarge
                else resultOf r = some (Rsa.Spec.rsassaPkcs1v15Verify h (octKey n e)
                  (oct message.val) (oct signature.val)) ⦄ ⦄ := by
  apply WP.spec_mono (new_spec n e)
  rintro (key | x) hk
  · obtain ⟨hv, hk⟩ := hk
    intro sha2 id message signature
    apply WP.spec_mono (verify_pkcs1v15_spec (sha2_lawful sha2) id key hv message signature)
    intro r hr
    rw [octKey_eq, ← hk]
    cases id <;> first | exact hr | exact ⟨rfl, hr⟩
  · intro H M S
    exact pkcs1v15_invalid_key H _ M S _ (by rw [octKey_eq]; exact hk)

/-- Headline: `PublicKey::new` then `verify_pss` with the crate's `Sha2` is RSASSA-PSS-VERIFY on
the octets given, for every key, pair of hashes, salt length, message and signature. -/
theorem verify_pss_correct (n e : Slice Std.U8) :
    public_key.PublicKey.new n e ⦃ k => match k with
      | .Err x => ∀ P M S, Rsa.Spec.rsassaPssVerify P (octKey n e) M S =
          .error (.invalidKey (keyError x))
      | .Ok key => ∀ (sha2 : hash_id.Sha2) (params : pss.PssParams)
          (message signature : Slice Std.U8),
          verify.verify_pss hash_id.Sha2.Insts.Rsa_verifyHash_idHashes sha2 params key message
            signature ⦃ r =>
              match (idS params.hash).hash?, (idS params.mgf_hash).hash? with
              | some h, some mh =>
                if signature.length = (octKey n e).k ∧ 8192 < (octKey n e).modBits then
                  r = .Err .ModulusTooLarge
                else resultOf r = some (Rsa.Spec.rsassaPssVerify (paramsOf h mh params) (octKey n e)
                  (oct message.val) (oct signature.val))
              | _, _ => r = .Err .UnsupportedHash ⦄ ⦄ := by
  apply WP.spec_mono (new_spec n e)
  rintro (key | x) hk
  · obtain ⟨hv, hk⟩ := hk
    intro sha2 params message signature
    rw [octKey_eq, ← hk]
    exact verify_pss_spec (sha2_lawful sha2) params key hv message signature
  · intro P M S
    exact pss_invalid_key P _ M S _ (by rw [octKey_eq]; exact hk)

theorem rsassaPkcs1v15VerifyUnprefixed_eq (K : Rsa.Spec.PublicKey) (D S : ByteArray)
    (hK : K.check = .ok ()) : Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed K D S =
      if S.size ≠ K.k then .error .signatureLength
      else match Rsa.Spec.representative K S with
        | .error e => .error e
        | .ok m => match Rsa.Spec.i2osp m K.k with
          | none => .error .integerTooLarge
          | some EM => match Rsa.Spec.emsaPkcs1v15EncodeUnprefixed D K.k with
            | .error .messageTooLong => .error .messageTooLong
            | .error .emLenTooShort => .error .modulusTooShort
            | .ok EM' => if EM.data == EM'.data then .ok () else .error .encodingMismatch := by
  unfold Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed
  rw [hK]
  by_cases h1 : S.size ≠ K.k
  · rw [ite_eq_left h1]
    simp only [h1, ne_eq, not_false_eq_true, ite_true]
    rfl
  rw [ite_eq_right h1]
  simp only [h1, ite_false]
  cases Rsa.Spec.representative K S with
  | error e => rfl
  | ok m =>
    cases hm : Rsa.Spec.i2osp m K.k with
    | none => simp only [Except.mapError, Bind.bind, Except.bind, hm]; rfl
    | some EM =>
      simp only [Except.mapError, Bind.bind, Except.bind, hm]
      cases Rsa.Spec.emsaPkcs1v15EncodeUnprefixed D K.k with
      | error e => cases e <;> rfl
      | ok EM' =>
        by_cases hq : (EM.data == EM'.data) = true
        · simp only [hq, ite_true]; rfl
        · simp only [hq]; rfl

/-- What `verify_pkcs1v15_unprefixed` returns: `ModulusTooLarge` above 8,192 bits once the length
check passes, and otherwise the specification's result for the data as the signer padded it. -/
theorem verify_pkcs1v15_unprefixed_spec (key : public_key.PublicKey) (hv : ValidKey key)
    (data signature : Slice Std.U8) (hdata : data.length + 11 ≤ Usize.max) :
    verify.verify_pkcs1v15_unprefixed key data signature ⦃ r =>
      if signature.length = (keyOf key).k ∧ 8192 < (keyOf key).modBits then r = .Err .ModulusTooLarge
      else resultOf r = some (Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (keyOf key) (oct data.val)
        (oct signature.val)) ⦄ := by
  obtain ⟨hpos, hk, hbits⟩ := key_sizes key hv
  have hz := (leading_zeros_u8 _ (hv.n_trimmed hpos)).1
  have hbig : 8192 < (keyOf key).modBits ↔ 1024 < key.n.length := by
    simp only [Slice.length]; omega
  unfold verify.verify_pkcs1v15_unprefixed
  step with representative_spec key hv signature _ as ⟨r, b, hr⟩
  rw [rsassaPkcs1v15VerifyUnprefixed_eq _ _ _ hv.check]
  simp only [hbig, hk, size_oct]
  have hsl : signature.length = signature.val.length := rfl
  have hnl : key.n.length = key.n.val.length := rfl
  by_cases h1 : signature.length ≠ key.n.length
  · simp only [h1, ite_true, ne_eq, not_false_eq_true] at hr
    have h1' : ¬ signature.val.length = key.n.val.length := h1
    simp [hr, h1', core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, resultOf, refusalOf]
  have h1' : signature.val.length = key.n.val.length := by simpa using h1
  simp only [h1, ite_false] at hr
  by_cases h2 : 1024 < key.n.length
  · simp only [h2, ite_true] at hr
    simp [hr, h1', h2, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
  simp only [h2, ite_false] at hr
  simp only [hsl, h1', h2, and_false, ite_false, ne_eq, not_true_eq_false]
  cases hm : Rsa.Spec.representative (keyOf key) (oct signature.val) with
  | error e =>
    rw [hm] at hr
    obtain ⟨rfl, hr⟩ := hr
    simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, resultOf, refusalOf]
  | ok m =>
  rw [hm] at hr
  obtain ⟨em, rfl, hel, hem⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hel' : em.val.length = key.n.val.length := hel
  rw [← hem, ← hel', i2osp_oct]
  step with emsa_pkcs1v15_unprefixed_matches_spec data em hdata as ⟨r1, hr1⟩
  unfold UnprefixedPost at hr1
  rw [show em.length = em.val.length from rfl] at hr1
  cases he : Rsa.Spec.emsaPkcs1v15EncodeUnprefixed (oct data.val) em.val.length with
  | error e =>
    rw [he] at hr1
    cases e <;> simp only at hr1 <;> simp [hr1, WP.spec_ok, resultOf, refusalOf]
  | ok EM' =>
    rw [he] at hr1
    simp only at hr1
    have hd : ((oct em.val).data == EM'.data) = decide (oct em.val = EM') := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h => ByteArray.ext h, fun h => by rw [h]⟩
    simp only [hr1, hd]
    by_cases hq : oct em.val = EM'
    · simp [hq, WP.spec_ok, resultOf]
    · simp [hq, WP.spec_ok, resultOf, refusalOf]

theorem pkcs1v15_unprefixed_invalid_key (K : Rsa.Spec.PublicKey) (D S : ByteArray)
    (x : Rsa.Spec.KeyError) (h : K.check = .error x) :
    Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed K D S = .error (.invalidKey x) := by
  unfold Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed; rw [h]; rfl

/-- Headline: `PublicKey::new` then `verify_pkcs1v15_unprefixed` is RSASSA-PKCS1-V1_5-VERIFY
with the unprefixed encoding on the octets given, for every key and signature, and all data
Rust can hold in a slice, whose length is at most `isize::MAX`. The library's one own refusal is
stated exactly: a modulus above 8,192 bits with a signature of its length. -/
theorem verify_pkcs1v15_unprefixed_correct (n e : Slice Std.U8) :
    public_key.PublicKey.new n e ⦃ k => match k with
      | .Err x => ∀ D S, Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (octKey n e) D S =
          .error (.invalidKey (keyError x))
      | .Ok key => ∀ (data signature : Slice Std.U8), data.length + 11 ≤ Usize.max →
          verify.verify_pkcs1v15_unprefixed key data signature ⦃ r =>
            if signature.length = (octKey n e).k ∧ 8192 < (octKey n e).modBits then
              r = .Err .ModulusTooLarge
            else resultOf r = some (Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (octKey n e)
              (oct data.val) (oct signature.val)) ⦄ ⦄ := by
  apply WP.spec_mono (new_spec n e)
  rintro (key | x) hk
  · obtain ⟨hv, hk⟩ := hk
    intro data signature hdata
    rw [octKey_eq, ← hk]
    exact verify_pkcs1v15_unprefixed_spec key hv data signature hdata
  · intro D S
    exact pkcs1v15_unprefixed_invalid_key _ D S _ (by rw [octKey_eq]; exact hk)

end RsaVerify
