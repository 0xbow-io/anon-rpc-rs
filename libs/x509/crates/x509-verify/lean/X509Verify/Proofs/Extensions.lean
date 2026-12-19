import X509Verify.Proofs.GeneralName

/-!
# The extensions a TLS client processes (RFC 5280 §4.2.1)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## basicConstraints -/

/-- A path length above `u64::MAX` reads as `u64::MAX`. -/
def lenRel (a : Std.U64) (b : Nat) : Prop := a.val = min b U64.max

structure BcRel (a : extensions.BasicConstraints) (b : BasicConstraints) : Prop where
  ca : a.ca = b.ca
  pathLen : Option.Rel lenRel a.path_len b.pathLen

theorem is_negative_spec (c : Slice Std.U8) {i : Int} (h : decodeInteger (bytes c.val) = .ok i) :
    der.integer_is_negative c ⦃ b => b = decide (i < 0) ⦄ := by
  obtain ⟨b0, rest, hc⟩ : ∃ b0 rest, c.val = b0 :: rest := by
    cases hc : c.val with
    | nil => rw [hc] at h; cases h
    | cons b0 rest => exact ⟨b0, rest, rfl⟩
  have hv : i = twosComplement (bytes c.val) := by
    cases rest with
    | nil => simpa [hc, bytes, decodeInteger, eq_comm] using h
    | cons b1 rest =>
      simp only [hc, bytes, List.map_cons, decodeInteger] at h ⊢
      split at h
      · cases h
      · simpa [eq_comm] using h
  unfold der.integer_is_negative
  rw [slice_is_empty, bind_ok]
  have hne : decide (c.val = []) = false := by simp [hc]
  simp only [hne, Bool.false_eq_true, ite_false]
  rw [index_usize_spec c 0#usize (by simp [Slice.length, hc]), bind_ok]
  have h0 : c.val[(0#usize : Std.Usize).val]! = b0 := by simp [hc]
  rw [h0]
  simp only [WP.spec_ok]
  by_cases hneg : 128 ≤ b0.val
  · have hd : decide (b0 ≥ 128#u8) = true := by simp; scalar_tac
    have : i < 0 := by
      rw [hv]; exact twos_neg _ (by simp [bytes, hc, byte_toNat, hneg]) (by simp [bytes, hc])
    rw [hd, decide_eq_true this]
  · have hd : decide (b0 ≥ 128#u8) = false := by simp; scalar_tac
    have : ¬i < 0 := by
      rw [hv, twos_nonneg _ (by simp [bytes, hc, byte_toNat]; omega)]; omega
    rw [hd, decide_eq_false this]

theorem try_from_spec {src : UScalarTy} (tgt : UScalarTy) (v : UScalar src) :
    core.num.tryFromUScalar tgt v ⦃ x => match x with
      | .Ok w => w.val = v.val ∧ v.val ≤ UScalar.max tgt
      | .Err _ => UScalar.max tgt < v.val ⦄ := by
  unfold core.num.tryFromUScalar
  by_cases h : v.val ≤ UScalar.max tgt
  · rw [ite_eq_left h]
    have := UScalar.cast_inBounds_spec tgt v h
    simp only [lift, WP.spec_ok] at this
    simp only [WP.spec_ok]
    exact ⟨this, h⟩
  · rw [ite_eq_right h]
    simp only [WP.spec_ok]; omega

theorem max_u64 : core.num.U64.MAX.val = U64.max := by
  simp [core.num.U64.MAX, U64.max_eq, U64.rMax]

theorem u64_saturating_spec (c : Slice Std.U8) {i : Int} (h : decodeInteger (bytes c.val) = .ok i)
    (hi : 0 ≤ i) : extensions.u64_saturating c ⦃ x => lenRel x i.toNat ⦄ := by
  unfold extensions.u64_saturating
  refine WP.spec_bind (integer_to_u128_spec c i h) ?_
  intro o ho
  have h3 : U64.max = 2 ^ 64 - 1 := by simp [U64.max_eq]
  by_cases hc : 0 ≤ i ∧ i < 2 ^ 128
  · rw [ite_eq_left hc] at ho
    cases o with
    | none => cases ho
    | some v =>
      simp only [Option.map_some, Option.some.injEq] at ho
      refine WP.spec_bind (try_from_spec .U64 v) ?_
      intro x hx
      have hm : UScalar.max .U64 = U64.max := by simp [UScalar.max, U64.max, U64.numBits]
      cases x with
      | Ok w =>
        simp only [core.result.Result.unwrap_or, WP.spec_ok, lenRel]
        rw [hm] at hx; omega
      | Err _ =>
        simp only [core.result.Result.unwrap_or, WP.spec_ok, lenRel, max_u64]
        rw [hm] at hx; omega
  · rw [ite_eq_right hc] at ho
    cases o with
    | some v => cases ho
    | none =>
      simp only [WP.spec_ok, lenRel, max_u64]
      omega

theorem basic_constraints_spec (v : Slice Std.U8) :
    extensions.basic_constraints v ⦃ x =>
      Match BcRel x (BasicConstraints.decode (bytes v.val)) ⦄ := by
  unfold extensions.basic_constraints BasicConstraints.decode
  tags
  matches (only_spec v der.SEQUENCE tag_SEQUENCE) with e s hs hr
  obtain ⟨⟨rfl, hw⟩, _⟩ := hr
  reads (optional_spec (inBounds_new e.contents) (utag 1#u32) (T := tagBoolean) rfl)
    with p q r2 hs2 hr2 hb2
  obtain ⟨rfl, hp⟩ := hr2
  cases p with
  | none =>
    simp only [Option.map_none]
    accepted
    reads (optional_spec hb2 (utag 2#u32) (T := tagInteger) rfl) with p q r3 hs3 hr3 hb3
    obtain ⟨rfl, hp⟩ := hr3
    cases p with
    | none =>
      simp only [Option.map_none]
      accepted
      finishes hb3
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨rfl, .none⟩
    | some p =>
      simp only [Option.map_some]
      accepted
      agrees (check_integer_spec p.contents) with u i h4 h5
      refine WP.spec_bind (is_negative_spec p.contents h4) ?_
      rintro _ rfl
      by_cases hi : i < 0
      · simp [hi, errE, cert_bind_err]
      · simp only [hi, decide_false, Bool.false_eq_true, ite_false]
        refine WP.spec_bind (u64_saturating_spec p.contents h4 (by omega)) ?_
        intro n hn
        accepted
        finishes hb3
        simp only [WP.spec_ok, match_ok_ok]
        exact ⟨rfl, .some hn⟩
  | some p =>
    simp only [Option.map_some]
    accepted
    agrees (decode_boolean_spec p.contents) with d d' h2 h3
    subst h3
    cases d with
    | false => simp [cert_bind_err, errE, err]
    | true =>
    simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    reads (optional_spec hb2 (utag 2#u32) (T := tagInteger) rfl) with p q r3 hs3 hr3 hb3
    obtain ⟨rfl, hp⟩ := hr3
    cases p with
    | none =>
      simp only [Option.map_none]
      accepted
      finishes hb3
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨rfl, .none⟩
    | some p =>
      simp only [Option.map_some]
      accepted
      agrees (check_integer_spec p.contents) with u i h4 h5
      refine WP.spec_bind (is_negative_spec p.contents h4) ?_
      rintro _ rfl
      by_cases hi : i < 0
      · simp [hi, errE, cert_bind_err]
      · simp only [hi, decide_false, Bool.false_eq_true, ite_false]
        refine WP.spec_bind (u64_saturating_spec p.contents h4 (by omega)) ?_
        intro n hn
        accepted
        finishes hb3
        simp only [WP.spec_ok, match_ok_ok]
        exact ⟨rfl, .some hn⟩

/-! ## keyUsage -/

theorem bits_unused {c : Bytes} {a : der.BitString} {b : BitString}
    (h : decodeBitString c = .ok b) (hr : bitRel a b) : a.unused.val < 8 := by
  rw [hr.1]
  cases c with
  | nil => cases h
  | cons u rest =>
    unfold decodeBitString at h
    by_cases h1 : u.toNat > 7 ∨ (rest.isEmpty ∧ u ≠ 0)
    · simp only [ite_eq_left h1] at h; cases h
    · simp only [ite_eq_right h1] at h
      by_cases h2 : (rest.getLastD 0).toNat % 2 ^ u.toNat ≠ 0
      · simp only [ite_eq_left h2] at h; cases h
      · simp only [ite_eq_right h2] at h
        cases h
        simp only [not_or] at h1 ⊢; omega

theorem key_usage_spec (v : Slice Std.U8) :
    extensions.key_usage v ⦃ x =>
      Match (fun a b => b = bitsOf a ∧ BitsOk a) x (KeyUsage.decode (bytes v.val)) ⦄ := by
  unfold extensions.key_usage KeyUsage.decode
  tags
  matches (only_spec v (utag 3#u32) (T := tagBitString) rfl) with e s hs hr
  obtain ⟨⟨rfl, hw⟩, _⟩ := hr
  agrees (decode_bit_string_spec e.contents) with a b hs2 hr2
  have hb := bits_of_rel hr2
  rw [slice_is_empty, bind_ok]
  have he : b.bytes.isEmpty = decide (a.bytes.val = []) := by
    rw [← hr2.2]; cases a.bytes.val <;> simp [bytes]
  rw [he]
  by_cases hn : a.bytes.val = []
  · simp only [hn, decide_true, ite_true, cert_bind_err, WP.spec_ok, match_err_err, errE]
  · simp only [hn, decide_false, Bool.false_eq_true, ite_false]
    refine WP.spec_bind (named_bits_minimal_spec a b hr2 (bits_unused hs2 hr2)) ?_
    rintro _ rfl
    cases b.namedBitsMinimal with
    | true =>
      simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, WP.spec_ok, match_ok_ok]
      exact ⟨hb, ⟨_, by rw [← hb]; exact hs2⟩⟩
    | false => simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, cert_bind_err,
        WP.spec_ok, match_err_err, errE, err]

/-! ## Lists -/

/-- The octets of a list are the specification's list. -/
def ListRel {β : Type} (p : Parser β) (c : Slice Std.U8) (l : List β) : Prop :=
  sequenceOf p (bytes c.val) = .ok l

theorem zero_count {n : Std.Usize} {β : Type} {l : List β} (hn : n.val = l.length) :
    (n = 0#usize) = (l.isEmpty = true) := by
  rw [UScalar.eq_equiv, hn, List.isEmpty_iff, ← List.length_eq_zero_iff]; rfl

theorem ext_key_usage_spec (v : Slice Std.U8) :
    extensions.ext_key_usage v ⦃ x =>
      Match (ListRel oid) x (ExtKeyUsage.decode (bytes v.val)) ⦄ := by
  unfold extensions.ext_key_usage ExtKeyUsage.decode
  matches (only_spec v der.SEQUENCE tag_SEQUENCE) with e s hs hr
  obtain ⟨⟨rfl, hw⟩, _⟩ := hr
  refine WP.spec_bind (components_spec extensions.KeyPurpose.Insts.X509_verifyScanComponent0Tuple
    () e.contents () oid (fun _ _ => True) trivial ?_) ?_
  · intro r count l s hb hc hl ht _
    change extensions.KeyPurpose.Insts.X509_verifyScanComponent0Tuple.read () r count s ⦃ _ ⦄
    unfold extensions.KeyPurpose.Insts.X509_verifyScanComponent0Tuple.read
    refine WP.spec_bind (oid_spec hb) ?_
    rintro ⟨x, r2⟩ hx
    rcases reads_cases hx with ⟨a, b, rfl, hs, _, hb2⟩ | ⟨e, rfl, hs⟩
    · accepted; simp [Component, hs, hb2]
    · refused; simp [Component, hs]
  · rintro ⟨x, s⟩ hx
    unfold Listed at hx
    rcases match_cases hx with ⟨n, l, hx, hs, hn, _⟩ | ⟨e, hx, hs⟩ <;> simp only at hx <;> subst hx
    · simp only [elt_contents, hs]
      accepted
      simp only [zero_count hn]
      cases hl : l.isEmpty with
      | true => simp [cert_bind_err, errE]
      | false =>
        simp only [ite_false, Bool.false_eq_true, WP.spec_ok, match_ok_ok]
        exact hs
    · simp only [elt_contents, hs]
      refused

/-! ## subjectAltName -/

/-- Whether an address has the length of an IPv4 or IPv6 address. -/
def addressLength : GeneralName → Bool
  | .ipAddress b => b.length = 4 ∨ b.length = 16
  | _ => true

theorem address_length_spec (g : extensions.GeneralName) :
    extensions.address_length g ⦃ b => b = addressLength (gnOf g) ⦄ := by
  cases g <;> simp only [extensions.address_length, WP.spec_ok, gnOf, addressLength]
  case Ip b =>
    have h4 : (Slice.len b = 4#usize) = (b.val.length = 4) := by rw [UScalar.eq_equiv]; rfl
    have h16 : (Slice.len b = 16#usize) = (b.val.length = 16) := by rw [UScalar.eq_equiv]; rfl
    simp only [h4, h16, bytes, List.length_map]
    by_cases h : b.val.length = 4 <;> simp [h]

theorem lengths_loop : ∀ l : List GeneralName,
    (forIn (m := Except X509.Spec.Error) l PUnit.unit fun g _ => (match g with
      | .ipAddress b => if b.length ≠ 4 ∧ b.length ≠ 16 then (do
          (Except.error .ipAddressLength : Except X509.Spec.Error PUnit)
          Except.ok (ForInStep.yield PUnit.unit)) else Except.ok (ForInStep.yield PUnit.unit)
      | _ => Except.ok (ForInStep.yield PUnit.unit))) =
      if l.all addressLength then .ok PUnit.unit else .error .ipAddressLength
  | [] => rfl
  | g :: l => by
    have ih := lengths_loop l
    rw [List.forIn_cons, List.all_cons]
    cases g with
    | ipAddress b =>
      by_cases h : b.length = 4 ∨ b.length = 16
      · have h2 : ¬(b.length ≠ 4 ∧ b.length ≠ 16) := by omega
        simp only [h2, ite_false, addressLength, h, decide_true, Bool.true_and]
        exact ih
      · have h2 : b.length ≠ 4 ∧ b.length ≠ 16 := by omega
        have h3 : addressLength (.ipAddress b) = false := by simp [addressLength, h]
        simp only [ite_eq_left h2, h3, Bool.false_and, Bool.false_eq_true, ite_false]
        rfl
    | _ => simp only [addressLength, Bool.true_and]; exact ih

theorem subject_alt_name_spec (v : Slice Std.U8) :
    extensions.subject_alt_name v ⦃ x =>
      Match (fun a b => ListRel generalName a b ∧ b.all addressLength) x
        (GeneralNames.decode (bytes v.val)) ⦄ := by
  unfold extensions.subject_alt_name GeneralNames.decode
  matches (only_spec v der.SEQUENCE tag_SEQUENCE) with e s hs hr
  obtain ⟨⟨rfl, hw⟩, _⟩ := hr
  refine WP.spec_bind (components_spec extensions.AltName.Insts.X509_verifyScanComponent0Bool
    () e.contents true generalName (fun l s => s = l.all addressLength) rfl ?_) ?_
  · intro r count l s hb hc hl ht hi
    change extensions.AltName.Insts.X509_verifyScanComponent0Bool.read () r count s ⦃ _ ⦄
    unfold extensions.AltName.Insts.X509_verifyScanComponent0Bool.read
    refine WP.spec_bind (general_name_spec hb) ?_
    rintro ⟨x, r2⟩ hx
    rcases reads_cases hx with ⟨a, b, rfl, hs, ⟨rfl, hok⟩, hb2⟩ | ⟨e, rfl, hs⟩
    · accepted
      refine WP.spec_bind (address_length_spec a) ?_
      rintro _ rfl
      cases h : addressLength (gnOf a) <;> simp [Component, hs, hb2, hi, h]
    · refused; simp [Component, hs]
  · rintro ⟨x, s⟩ hx
    unfold Listed at hx
    rcases match_cases hx with ⟨n, l, hx, hs, hn, hi⟩ | ⟨e, hx, hs⟩ <;> simp only at hx <;> subst hx
    · simp only at hi
      subst hi
      simp only [elt_contents, hs]
      accepted
      simp only [zero_count hn]
      cases hl : l.isEmpty with
      | true => simp [cert_bind_err, errE]
      | false =>
        cases ha : l.all addressLength with
        | true =>
          simp only [Bool.false_eq_true, ite_false, ite_true, WP.spec_ok]
          refine (congrArg (fun z : Except X509.Spec.Error PUnit =>
            Match _ _ (z >>= fun _ => Except.ok l)) (lengths_loop l)).mpr ?_
          simp only [ha, ite_true, cert_bind_ok, match_ok_ok]
          exact ⟨hs, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          refine (congrArg (fun z : Except X509.Spec.Error PUnit =>
            Match _ _ (z >>= fun _ => Except.ok l)) (lengths_loop l)).mpr ?_
          simp only [ha, Bool.false_eq_true, ite_false, cert_bind_err, match_err_err, errE]
    · simp only [elt_contents, hs]
      refused

end X509Verify
