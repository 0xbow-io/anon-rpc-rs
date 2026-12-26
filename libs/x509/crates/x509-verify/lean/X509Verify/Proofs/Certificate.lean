import X509Verify.Proofs.ExtensionList

/-!
# Decoding a certificate (RFC 5280 §4.1)

`certificate_decode_spec` in `Size.lean` says that `Certificate::decode` accepts exactly the octets that the specification's
`Certificate.decode` accepts, returns the same certificate, and refuses with the same error.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

theorem version_spec {r : reader.Reader} (h : InBounds r) :
    cert.version r ⦃ x => Reads (fun a b => b = (a.1.val, bytes a.2.val)) x (version (left r)) ⦄ := by
  unfold cert.version X509.Spec.version
  tags
  accepted
  reads (optional_spec h (ctag true 0#u32) (T := ctxC 0) rfl) with p q r1 hs1 hr1 hb1
  obtain ⟨rfl, hp⟩ := hr1
  cases p with
  | none =>
    simp only [Option.map_none, lift, bind_ok, WP.spec_ok, Reads, parser_pure, match_ok_ok]
    exact ⟨by rw [empty_slice]; rfl, hb1, trivial⟩
  | some p =>
    simp only [Option.map_some]
    accepted
    reads (integer_spec (inBounds_new p.contents)) with v w r2 hs2 hr2 hb2
    obtain ⟨rfl, hv⟩ := hr2
    finishes hb2
    have h0 := decodeInteger_small hv 0 (by omega)
    have h1 := decodeInteger_small hv 1 (by omega)
    have h2 := decodeInteger_small hv 2 (by omega)
    by_cases hlen : v.length = 1
    · have hne : ((Slice.len v) != 1#usize) = false := by
        simp [bne_eq_false_iff_eq, UScalar.eq_equiv, hlen]
      rw [hne]
      simp only [Bool.false_eq_true, ite_false]
      refine WP.spec_bind (Slice.index_usize_spec v 0#usize (by simp [hlen])) ?_
      intro o ho
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (show v.val.length = 1 from hlen)
      have hoc : o = c := by simp [ho, hc]
      subst hoc
      have hb : bytes v.val = [byte o] := by simp [bytes, hc]
      rw [hb] at h0 h1 h2
      have key : ∀ n : Nat, n < 128 → ([byte o] = [UInt8.ofNat n] ↔ o.val = n) := by
        intro n hn
        rw [List.cons.injEq, and_iff_left rfl, ← UInt8.toNat_inj, byte_toNat]
        simp; omega
      rw [key _ (by omega)] at h0 h1 h2
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
      simp only [h0, h1, h2]
      split
      · simp only [show (0#8#uscalar : Std.U8).val = 0 from rfl, ite_true, cert_bind_err, WP.spec_ok,
          Reads, match_err_err, errE, err]
      · simp only [show (1#8#uscalar : Std.U8).val = 1 from rfl, show ¬(1 = 0) by omega, ite_true,
          ite_false, WP.spec_ok, Reads, match_ok_ok]
        exact ⟨rfl, hb1, trivial⟩
      · simp only [show (2#8#uscalar : Std.U8).val = 2 from rfl, show ¬(2 = 0) by omega,
          show ¬(2 = 1) by omega, ite_true, ite_false, WP.spec_ok, Reads, match_ok_ok]
        exact ⟨rfl, hb1, trivial⟩
      · rename_i n0 n1 n2
        have e0 : o.val ≠ 0 := fun h => n0 (UScalar.eq_of_val_eq h)
        have e1 : o.val ≠ 1 := fun h => n1 (UScalar.eq_of_val_eq h)
        have e2 : o.val ≠ 2 := fun h => n2 (UScalar.eq_of_val_eq h)
        simp only [e0, e1, e2, ite_false, WP.spec_ok, Reads, match_err_err, errE]
    · have hne : ((Slice.len v) != 1#usize) = true := by
        simp [hlen]
      rw [hne]
      have no : ∀ n : UInt8, bytes v.val ≠ [n] := by
        intro n hn
        have := congrArg List.length hn
        simp [bytes] at this; exact hlen this
      have n0 : intOf v ≠ 0 := fun h => no _ (h0.mp (by simpa using h))
      have n1 : intOf v ≠ 1 := fun h => no _ (h1.mp (by simpa using h))
      have n2 : intOf v ≠ 2 := fun h => no _ (h2.mp (by simpa using h))
      simp [n0, n1, n2, Reads, errE]

theorem unique_id_spec {r : reader.Reader} (h : InBounds r) (n : Std.U32)
    {N : Nat} (hn : n.val = N) :
    cert.unique_id r n ⦃ x => Reads (fun a b => b = a.map bitsOf ∧ ∀ c, a = some c → BitsOk c) x
      (uniqueId N (left r)) ⦄ := by
  subst hn
  unfold cert.unique_id uniqueId
  tags
  accepted
  reads (optional_spec h (ctag false n) (T := ctx n.val) rfl) with p q r1 hs1 hr1 hb1
  obtain ⟨rfl, hp⟩ := hr1
  cases p with
  | none =>
    simp only [Option.map_none, WP.spec_ok, Reads, parser_pure, match_ok_ok]
    exact ⟨⟨trivial, by simp⟩, hb1, trivial⟩
  | some p =>
    simp only [Option.map_some]
    accepted
    agrees (decode_bit_string_spec p.contents) with u v hs2 hr2
    have := bits_of_rel hr2
    subst this
    simp only [WP.spec_ok, Reads, match_ok_ok]
    exact ⟨⟨rfl, fun c hc => by cases hc; exact ⟨_, hs2⟩⟩, hb1, trivial⟩

theorem rest_spec {r : reader.Reader} (h : InBounds r) :
    reader.Reader.rest r ⦃ x => bytes x.val = left r ⦄ := by
  unfold reader.Reader.rest
  refine WP.spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    { start := r.pos } r.input h) ?_
  intro x hx
  simp [hx, left, suffix, bytes, List.map_drop]

def tbsOf (t : cert.TbsCertificate) : TbsCertificate where
  version := t.version.val
  versionEncoding := bytes t.version_encoding.val
  serial := intOf t.serial
  signature := algOf t.signature
  issuer := nameOf t.issuer
  validity := validityOf t.validity
  subject := nameOf t.subject
  spki := spkiOf t.spki
  issuerUniqueId := t.issuer_unique_id.map bitsOf
  subjectUniqueId := t.subject_unique_id.map bitsOf
  extensions := extsOf t.extensions
  afterSpki := bytes t.after_spki.val
  encoding := bytes t.encoding.val

/-- A `TBSCertificate` that decoded. -/
structure TbsOk (t : cert.TbsCertificate) : Prop where
  serial : decodeInteger (bytes t.serial.val) = .ok (intOf t.serial)
  signature : AlgOk t.signature
  issuer : NameOk t.issuer
  validity : ValidityOk t.validity
  subject : NameOk t.subject
  subject_whole : NameWhole t.subject
  spki : SpkiOk t.spki
  extensions : ExtsOk t.extensions

theorem bne_val (a b : Std.U8) : (a != b) = decide (a.val ≠ b.val) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, UScalar.eq_equiv]

/-- A `TBSCertificate` that decoded, with the values its extensions hold. -/
def TbsValues (a : cert.TbsCertificate × extensions.Values) (b : TbsCertificate) : Prop :=
  b = tbsOf a.1 ∧ TbsOk a.1 ∧ Collected (extsOf a.1.extensions) a.2

theorem tbs_certificate_spec {r : reader.Reader} (h : InBounds r) :
    cert.tbs_certificate r ⦃ x => Reads TbsValues x (tbsCertificate (left r)) ⦄ := by
  unfold cert.tbs_certificate tbsCertificate
  accepted
  reads (element_spec h der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  reads (version_spec (inBounds_new e.contents)) with v v' r2 hs2 hr2 hb2
  subst hr2
  obtain ⟨vn, ve⟩ := v
  reads (integer_spec hb2) with n n' r3 hs3 hr3 hb3
  obtain ⟨rfl, hn⟩ := hr3
  reads (algorithm_identifier_spec hb3) with a a' r4 hs4 hr4 hb4
  obtain ⟨rfl, ha⟩ := hr4
  reads (name_spec hb4) with i i' r5 hs5 hr5 hb5
  obtain ⟨rfl, hi, -⟩ := hr5
  reads (validity_spec hb5) with d d' r6 hs6 hr6 hb6
  obtain ⟨rfl, hd⟩ := hr6
  reads (name_spec hb6) with j j' r7 hs7 hr7 hb7
  obtain ⟨rfl, hj, hj2⟩ := hr7
  reads (spki_spec hb7) with k k' r8 hs8 hr8 hb8
  obtain ⟨rfl, hk⟩ := hr8
  refine WP.spec_bind (rest_spec hb8) ?_
  intro after hafter
  reads (unique_id_spec hb8 1#u32 (N := 1) rfl) with u u' r9 hs9 hr9 hb9
  obtain ⟨rfl, hu⟩ := hr9
  reads (unique_id_spec hb9 2#u32 (N := 2) rfl) with w w' r10 hs10 hr10 hb10
  obtain ⟨rfl, hw2⟩ := hr10
  reads (extensions_spec hb10) with x x' r11 hs11 hr11 hb11
  obtain ⟨x, xv⟩ := x
  obtain ⟨rfl, hx, hxv⟩ := hr11
  simp only [Aeneas.Std.uncurry_apply_pair, WP.uncurry'_pair]
  rw [extensions_empty x hx]
  have hv : ∀ n : Std.U8, vn = n ↔ vn.val = n.val := fun n => UScalar.eq_equiv ..
  have done : ∀ {y : core.result.Result (cert.TbsCertificate × extensions.Values) error.Error}
      {m : Nat}, m = vn.val →
      y = .Ok (⟨vn, ve, n, a, i, d, j, k, u, w, x, after, e.encoding⟩, xv) →
      Reads TbsValues (y, r1) (.ok (⟨m, bytes ve.val, intOf n, algOf a,
        nameOf i, validityOf d, nameOf j, spkiOf k, u.map bitsOf, w.map bitsOf, extsOf x, left r8,
        bytes e.encoding.val⟩, left r1)) := by
    rintro _ _ rfl rfl
    exact ⟨⟨by simp [tbsOf, hafter], ⟨hn, ha, hi, hd, hj, hj2, hk, hx⟩, hxv⟩, hb1, rfl⟩
  obtain ⟨y, hy, hc⟩ := spec_returns (finish_spec hb11)
  have e2 : (vn != 2#u8) = decide (vn.val ≠ 2) := bne_val vn 2#u8
  simp only [hy, e2, hv 0#u8, show (0#u8 : Std.U8).val = 0 from rfl, Option.isSome_map,
    core.option.Option.is_some]
  rcases hc with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;> accepted <;>
    cases u.isSome <;> cases w.isSome <;> cases (extsOf x).isEmpty <;>
    by_cases h0 : vn.val = 0 <;> by_cases h2 : vn.val = 2 <;>
    first
    | (exfalso; omega)
    | (simp only [h0, h2, hl, show ¬(0 : Nat) = 2 by omega, show ¬(2 : Nat) = 0 by omega, decide_true, decide_false, ite_true, ite_false, ne_eq, not_true,
        not_false_eq_true, Bool.false_eq_true, Bool.not_true, Bool.not_false, or_true, true_or,
        or_self, and_true, and_false, and_self, cert_bind_ok, cert_bind_err,
        WP.spec_ok]
       first
       | exact done h0.symm rfl
       | exact done h2.symm rfl
       | exact done rfl rfl
       | (simp only [Reads, match_err_err, errE]; done)
       | (refused <;> rfl))

def certOf (c : cert.Certificate) : Certificate :=
  ⟨tbsOf c.tbs, algOf c.signature_algorithm, bitsOf c.signature_value, bytes c.encoding.val⟩

/-- The parts of a certificate that decoded. -/
structure CertParts (c : cert.Certificate) : Prop where
  tbs : TbsOk c.tbs
  algorithm : AlgOk c.signature_algorithm
  signature : BitsOk c.signature_value
  whole : c.signature_value.unused.val = 0

/-- A certificate that decoded, with the values its extensions hold. -/
def CertValues (a : cert.Certificate × extensions.Values) (b : Certificate) : Prop :=
  b = certOf a.1 ∧ CertParts a.1 ∧ Collected (extsOf a.1.tbs.extensions) a.2

theorem certificate_values_spec (input : Slice Std.U8) :
    cert.Certificate.decode_values input ⦃ x =>
      Match CertValues x (Certificate.decode (bytes input.val)) ⦄ := by
  unfold cert.Certificate.decode_values Certificate.decode
  accepted
  reads (element_spec (inBounds_new input) der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  reads (tbs_certificate_spec (inBounds_new e.contents)) with t t' r2 hs2 hr2 hb2
  obtain ⟨t, tv⟩ := t
  obtain ⟨rfl, ht, htv⟩ := hr2
  simp only [Aeneas.Std.uncurry_apply_pair, WP.uncurry'_pair]
  reads (algorithm_identifier_spec hb2) with a a' r3 hs3 hr3 hb3
  obtain ⟨rfl, ha⟩ := hr3
  reads (bit_string_spec hb3) with b b' r4 hs4 hr4 hb4
  obtain ⟨rfl, hb⟩ := hr4
  finishes hb4
  rw [slice_ne_spec, bind_ok, show (0#u8 : Std.U8) = 0#u8 from rfl, bne_val]
  simp only [algOf, tbsOf, bitsOf, show (0#u8 : Std.U8).val = 0 from rfl]
  by_cases h1 : bytes a.encoding.val = bytes t.signature.encoding.val
  · by_cases h2 : b.unused.val = 0
    · simp only [h1, h2, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ne_eq, not_true,
        decide_false]
      finishes hb1
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨by simp [certOf, algOf, tbsOf, bitsOf, h1, h2], ⟨ht, ha, hb, h2⟩, htv⟩
    · simp [h1, h2, errE, cert_bind_err]
  · simp [h1, errE, cert_bind_err]

theorem certificate_parts_spec (input : Slice Std.U8) :
    cert.Certificate.decode input ⦃ x =>
      Match (fun a b => b = certOf a ∧ CertParts a) x (Certificate.decode (bytes input.val)) ⦄ := by
  unfold cert.Certificate.decode
  refine WP.spec_bind (certificate_values_spec input) ?_
  intro x hx
  rcases match_cases hx with ⟨⟨c, v⟩, b, rfl, hs, rfl, hp, -⟩ | ⟨e, rfl, hs⟩
  · rw [hs]
    accepted
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨by trivial, hp⟩
  · rw [hs]
    refused

end X509Verify
