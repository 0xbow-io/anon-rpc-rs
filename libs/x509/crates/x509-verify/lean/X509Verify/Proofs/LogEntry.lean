import X509Verify.Proofs.MtcCa
import X509Verify.Proofs.Consistency

/-!
# The log entry of a certificate (draft-ietf-plants-merkle-tree-certs-09 §5.2.1, §7.2)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

theorem spki_hash_header : bytes (Array.to_slice mtc.SPKI_HASH_HEADER).val = [0x04, 0x20] := by
  simp only [mtc.SPKI_HASH_HEADER, Array.make, Array.val_to_slice]; rfl

theorem tbs_cert_entry : bytes (Array.to_slice mtc.TBS_CERT_ENTRY).val = natToOctets tbsCertEntry 2 := by
  simp only [mtc.TBS_CERT_ENTRY, Array.make, Array.val_to_slice]; rfl

/-- The log entry, with the OCTET STRING's identifier and length octets written out. -/
theorem logEntry_eq (t : cert.TbsCertificate) (ext : Bytes) (h : Bytes)
    (hh : Mtc.hash (bytes t.spki.encoding.val) = h) (hl : h.length = 32) :
    logEntry (tbsOf t) ext = ext ++ natToOctets tbsCertEntry 2 ++ bytes t.version_encoding.val ++
      bytes t.issuer.encoding.val ++ bytes t.validity.encoding.val ++ bytes t.subject.encoding.val ++
      bytes t.spki.algorithm.encoding.val ++ [0x04, 0x20] ++ h ++ bytes t.after_spki.val := by
  have he : encodeTlv tagOctetString h = [0x04, 0x20] ++ h := by
    unfold encodeTlv
    rw [hl]; rfl
  unfold logEntry
  rw [show (tbsOf t).spki.encoding = bytes t.spki.encoding.val from rfl, hh, he]
  simp [tbsOf, nameOf, validityOf, spkiOf, algOf]

theorem entry_hash_spec (t : cert.TbsCertificate) (ext : Slice Std.U8)
    (hfit : ext.length + t.version_encoding.length + t.issuer.encoding.length +
      t.validity.encoding.length + t.subject.encoding.length + t.spki.algorithm.encoding.length +
      t.after_spki.length + 36 ≤ Usize.max) :
    mtc.entry_hash t ext ⦃ r =>
      if (logEntry (tbsOf t) (bytes ext.val)).length > 65535 then r = .Err .MtcEntryTooLarge
      else ∃ a, r = .Ok a ∧
        bytes a.val = Mtc.hash (0x00 :: logEntry (tbsOf t) (bytes ext.val)) ⦄ := by
  have hspki : ∃ h, Mtc.hash (bytes t.spki.encoding.val) = h ∧ h.length = 32 := by
    have h1 : (do
        let h ← sha2_hmac.sha256.Sha256.new
        let h1 ← sha2_hmac.sha256.Sha256.update h t.spki.encoding
        sha2_hmac.sha256.Sha256.finalize h1) ⦃ r =>
          bytes r.val = sha256 (bytes t.spki.encoding.val) ⦄ := by
      have hlt := slice_len_lt t.spki.encoding
      refine WP.spec_bind absorb_new ?_
      intro h hh
      refine WP.spec_bind (absorb _ h _ hh (by simpa using hlt)) ?_
      intro h1 hh1
      exact absorb_finalize _ h1 hh1 (by simpa using hlt)
    obtain ⟨r, -, hr⟩ := spec_returns h1
    refine ⟨_, hr.symm, ?_⟩
    rw [bytes_length]; simp
  obtain ⟨dg, hdg, hdl⟩ := hspki
  rw [logEntry_eq t _ dg hdg hdl]
  have l1 : ∀ s : Slice Std.U8, (bytes s.val).length = s.length := fun _ => bytes_length _
  have l2 : (natToOctets tbsCertEntry 2).length = 2 := rfl
  have l3 : (Array.to_slice mtc.TBS_CERT_ENTRY).length = 2 := by simp
  have l4 : (Array.to_slice mtc.SPKI_HASH_HEADER).length = 2 := by simp
  have l5 : mtc.HASH_SIZE.val = 32 := by unfold mtc.HASH_SIZE; rfl
  have l6 : mtc.MAX_LOG_ENTRY_OCTETS.val = 65535 := by unfold mtc.MAX_LOG_ENTRY_OCTETS; rfl
  simp only [List.length_append, l1, l2, hdl, List.length_cons, List.length_nil]
  have l0 : ∀ s : Slice Std.U8, (Slice.len s).val = s.length := by intro s; simp
  unfold mtc.entry_hash
  simp only [lift, bind_ok]
  step as ⟨i2, h2⟩
  step as ⟨i4, h4⟩
  step as ⟨i6, h6⟩
  step as ⟨i8, h8⟩
  step as ⟨i10, h10⟩
  step as ⟨i12, h12⟩
  step as ⟨i14, h14⟩
  step as ⟨i15, h15⟩
  step as ⟨i17, h17⟩
  have hmax : mtc.MAX_LOG_ENTRY_OCTETS.val = 65535 := l6
  have e0 : i17.val = ext.length + 2 + t.version_encoding.length + t.issuer.encoding.length +
      t.validity.encoding.length + t.subject.encoding.length +
      t.spki.algorithm.encoding.length + 2 + 32 + t.after_spki.length := by
    simp only [h17, h15, h14, h12, h10, h8, h6, h4, h2, l0, l3, l4, l5]
  by_cases hbig : i17 > mtc.MAX_LOG_ENTRY_OCTETS
  · have : i17.val > 65535 := by scalar_tac
    rw [ite_eq_left hbig]
    simp only [WP.spec_ok]
    rw [ite_eq_left (by omega)]
    exact trivial
  have hsmall : i17.val ≤ 65535 := by scalar_tac
  rw [ite_eq_right hbig]
  have hlt := slice_len_lt t.spki.encoding
  have v0 : ∀ s : Slice Std.U8, s.val.length = s.length := fun _ => rfl
  refine WP.spec_bind absorb_new ?_
  intro h0 hh0
  refine WP.spec_bind (absorb _ h0 _ hh0 (by simpa using hlt)) ?_
  intro hk hhk
  refine WP.spec_bind (absorb _ h0 _ hh0 (by simp)) ?_
  intro g1 hg1
  have l1' : (Array.to_slice (Array.make 1#usize [0#u8])).length = 1 := by simp
  refine WP.spec_bind (absorb _ g1 _ hg1 (by
    simp only [List.length_append, List.length_nil, v0, l1']; omega)) ?_
  intro g2 hg2
  refine WP.spec_bind (absorb _ g2 _ hg2 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3]; omega)) ?_
  intro g3 hg3
  refine WP.spec_bind (absorb _ g3 _ hg3 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3]; omega)) ?_
  intro g4 hg4
  refine WP.spec_bind (absorb _ g4 _ hg4 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3]; omega)) ?_
  intro g5 hg5
  refine WP.spec_bind (absorb _ g5 _ hg5 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3]; omega)) ?_
  intro g6 hg6
  refine WP.spec_bind (absorb _ g6 _ hg6 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3]; omega)) ?_
  intro g7 hg7
  refine WP.spec_bind (absorb _ g7 _ hg7 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3]; omega)) ?_
  intro g8 hg8
  refine WP.spec_bind (absorb _ g8 _ hg8 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3, l4]; omega)) ?_
  intro g9 hg9
  refine WP.spec_bind (absorb_finalize _ hk hhk (by simpa using hlt)) ?_
  intro a ha
  have l7 : (Array.to_slice a).length = 32 := by simp
  refine WP.spec_bind (absorb _ g9 _ hg9 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3, l4, l7]; omega)) ?_
  intro g10 hg10
  refine WP.spec_bind (absorb _ g10 _ hg10 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3, l4, l7]; omega)) ?_
  intro g11 hg11
  refine WP.spec_bind (absorb_finalize _ g11 hg11 (by
    simp only [List.length_append, List.length_nil, v0, l1', l3, l4, l7]; omega)) ?_
  intro r hr
  simp only [WP.spec_ok]
  rw [ite_eq_right (by omega)]
  refine ⟨r, rfl, ?_⟩
  rw [hr]
  have ha' : bytes (Array.to_slice a).val = dg := by
    rw [Array.val_to_slice, ha, ← hdg]
    simp [Mtc.hash]
  have hz : bytes (Array.to_slice (Array.make 1#usize [0#u8])).val = [0x00] := by
    simp only [Array.make, Array.val_to_slice]; rfl
  simp only [bytes_append, ha', hz, spki_hash_header, tbs_cert_entry, bytes_nil, List.nil_append]
  unfold Mtc.hash
  simp

end X509Verify
