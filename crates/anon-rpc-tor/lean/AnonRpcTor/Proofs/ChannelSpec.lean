/-
The CERTS check of `channel.rs` (`verify`) against the specifications of the primitives it
calls: each Ed25519 check is the ed25519 library's `verifyStellar` (RFC 8032 section 5.1.7, the
strict reading, `ed25519.verify_strict_spec`), the cross-certificate check is RFC 8017's
RSASSA-PKCS1-V1_5-VERIFY with the unprefixed encoding (`RsaVerify.verify_pkcs1v15_unprefixed_correct`)
over FIPS 180-4's SHA-256 of `"Tor TLS RSA/Ed25519 cross-certificate" | signed`
(`Sha2Hmac.C256.sha256_*_spec`), and the RSA identity is FIPS 180-4's SHA-1 of the DER key
(`Sha1.sha1_spec`).
-/
import AnonRpcTor.Proofs.Channel
import Ed25519.Proofs.Ed25519Strict
import RsaVerify.Proofs.Verify
import Sha1.Proofs.Hash
import Sha2Hmac.Proofs.Hash256

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Channel

open AnonRpcTor.Spec AnonRpcTor.Proofs

theorem of_spec_eq {α : Type} {x : Result α} {v : α} {P : α → Prop} (h : x ⦃ P ⦄) (hv : x = ok v) :
    P v := by
  rw [hv, WP.spec_ok] at h; exact h

theorem usize_lt (n : Nat) (h : n ≤ Usize.max) : n < 2 ^ 64 := by
  have : Usize.max < 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  omega

theorem cross_prefix_eq :
    cert.CROSS_CERT_PREFIX.val.map Sha2Hmac.w8 = Spec.Cert.CROSS_PREFIX.map UInt8.ofNat := by
  simp [cert.CROSS_CERT_PREFIX, Spec.Cert.CROSS_PREFIX]; decide +kernel

theorem w8_nats (l : List Std.U8) : l.map Sha2Hmac.w8 = (nats l).map UInt8.ofNat := by
  simp only [nats, List.map_map]
  apply List.map_congr_left
  intro x _
  exact Sha2Hmac.Common.w8_ofNat x

/-- The cross-certificate digest is FIPS 180-4's SHA-256 of
`"Tor TLS RSA/Ed25519 cross-certificate" | ED25519_KEY | EXPIRATION_DATE`, the octets the
certificate signs (cert-spec section 2.3). -/
theorem cross_digest_spec (xc : cert.RsaCrossCert) (hs : xc.signed.val.length + 37 < 2 ^ 64) :
    cert.RsaCrossCert.digest xc ⦃ d => Sha2Hmac.Model.bytes (d.val.map Sha2Hmac.w8) =
      Sha2.Spec.Bytes.sha256 (Sha2Hmac.Model.bytes
        ((Spec.Cert.CROSS_PREFIX ++ nats xc.signed.val).map UInt8.ofNat)) ⦄ := by
  unfold cert.RsaCrossCert.digest
  step with Sha2Hmac.C256.sha256_new_spec as ⟨h0, hh0⟩
  step with Sha2Hmac.C256.sha256_update_spec _ _ h0 cert.CROSS_CERT_PREFIX hh0
    (by simp [cert.CROSS_CERT_PREFIX, Slice.length]) as ⟨h1, hh1⟩
  have hp : cert.CROSS_CERT_PREFIX.val.length = 37 := by simp [cert.CROSS_CERT_PREFIX]
  step with Sha2Hmac.C256.sha256_update_spec _ _ h1 xc.signed hh1
    (by simp only [List.nil_append, hp, Slice.length]; omega) as ⟨h2, hh2⟩
  apply WP.spec_mono (Sha2Hmac.C256.sha256_finalize_spec _ h2 hh2
    (by simp only [List.nil_append, List.length_append, hp]; omega))
  intro d hd
  rw [hd, List.nil_append, List.map_append, cross_prefix_eq, w8_nats, List.map_append]

theorem parseEd_signed {l : List Nat} {c : Spec.Cert.EdCert} (h : Spec.Cert.parseEd l = .ok c) :
    c.signed = l.take (l.length - 64) := by
  unfold Spec.Cert.parseEd at h
  split at h
  · simp at h
  · split_ifs at h
    split at h
    · simp at h
    · split_ifs at h
      cases h
      rfl

theorem ed_signed_lt {b : Slice Std.U8} {c : cert.EdCert} (h : cert.EdCert.parse b = ok (.Ok c)) :
    c.signed.val.length + 64 < 2 ^ 64 := by
  have hs := of_spec_eq (Cert.ed_parse_spec b) h
  have he := parseEd_signed hs.1.symm
  have hl := congrArg List.length he
  simp only [nats, List.length_map, List.length_take] at hl
  have := usize_lt _ b.property
  have hb : b.val.length = b.length := rfl
  omega

theorem parseCross_signed {l : List Nat} {x : Spec.Cert.CrossCert}
    (h : Spec.Cert.parseCross l = some x) : x.signed.length ≤ 36 := by
  unfold Spec.Cert.parseCross at h
  dsimp only at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  simp

theorem cross_signed_le {b : Slice Std.U8} {c : cert.RsaCrossCert}
    (h : cert.RsaCrossCert.parse b = ok (.Ok c)) : c.signed.val.length ≤ 36 := by
  have hs := of_spec_eq (Cert.cross_parse_spec b) h
  have h1 := parseCross_signed hs.1.symm
  simpa [nats] using h1

/-- The certificate chain of `ChainHolds`, with each primitive's result replaced by its
specification's: Ed25519 `verifyStellar` for both Ed25519 signatures, RSASSA-PKCS1-V1_5-VERIFY
over the SHA-256 of the cross-certificate's prefixed signed octets, and SHA-1 of the DER key for
the RSA identity. -/
def ChainSpec (certs : link.Certs) (tls : Array Std.U8 32#usize) (ids : channel.RelayIds) :
    Prop :=
  ∃ (sb xb cb tb rsa n e : Slice Std.U8) (sc tc : cert.EdCert) (xc : cert.RsaCrossCert),
    link.Certs.only certs channel.CERT_TYPE_IDENTITY_V_SIGNING = ok (.Ok sb) ∧
    link.Certs.only certs channel.CERT_TYPE_RSA_ID_X509 = ok (.Ok xb) ∧
    link.Certs.only certs channel.CERT_TYPE_RSA_ID_V_IDENTITY = ok (.Ok cb) ∧
    link.Certs.only certs channel.CERT_TYPE_SIGNING_V_TLS = ok (.Ok tb) ∧
    cert.EdCert.parse sb = ok (.Ok sc) ∧ sc.cert_type.val = 4 ∧ sc.signed_with = some ids.ed_id ∧
    Ecc.Spec.Ed25519.verifyStellar _root_.ed25519.sha512L (ecc_25519.octets ids.ed_id)
      (_root_.ed25519.sOctets sc.signed) (ecc_25519.octets sc.signature) = true ∧
    channel.rsa_identity_key xb = ok (.Ok rsa) ∧ channel.rsa_numbers rsa = ok (.Ok (n, e)) ∧
    cert.RsaCrossCert.parse cb = ok (.Ok xc) ∧ xc.ed25519_key = ids.ed_id ∧
    Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (RsaVerify.octKey n e)
      (Sha2.Spec.Bytes.sha256 (Sha2Hmac.Model.bytes
        ((Spec.Cert.CROSS_PREFIX ++ nats xc.signed.val).map UInt8.ofNat)))
      (RsaVerify.oct xc.signature.val) = .ok () ∧
    cert.EdCert.parse tb = ok (.Ok tc) ∧ tc.cert_type.val = 5 ∧
    (tc.signed_with = none ∨ tc.signed_with = some sc.certified) ∧ tc.certified = tls ∧
    Ecc.Spec.Ed25519.verifyStellar _root_.ed25519.sha512L (ecc_25519.octets sc.certified)
      (_root_.ed25519.sOctets tc.signed) (ecc_25519.octets tc.signature) = true ∧
    Sha2Hmac.Model.bytes (ids.rsa_id.val.map Sha1.w8) =
      Sha1.Spec.Bytes.sha1 (Sha2Hmac.Model.bytes (rsa.val.map Sha1.w8))

/-- `verify` accepts only a chain whose signatures and digests are the specifications'. -/
theorem verify_spec (certs : link.Certs) (target : channel.Target)
    (tls : Array Std.U8 32#usize) (now : Std.U64) (skew : channel.Skew) (ids : channel.RelayIds)
    (h : channel.verify certs target tls now skew = ok (.Ok ids)) : ChainSpec certs tls ids := by
  obtain ⟨sb, xb, cb, tb, rsa, n, e, sc, tc, xc, key, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := verify_ok certs target tls now skew ids h
  have e8 := (of_spec_eq (_root_.ed25519.verify_strict_spec ids.ed_id sc.signed sc.signature
    (ed_signed_lt h5)) h8).mp rfl
  have e20 := (of_spec_eq (_root_.ed25519.verify_strict_spec sc.certified tc.signed tc.signature
    (ed_signed_lt h16)) h20).mp rfl
  have e21 := of_spec_eq (Sha1.sha1_spec rsa) h21
  have hd := of_spec_eq (cross_digest_spec xc (by have := cross_signed_le h12; omega)) h14
  have hk := of_spec_eq (RsaVerify.verify_pkcs1v15_unprefixed_correct n e) h11
  have hdl : d.to_slice.length + 11 ≤ Usize.max := by
    have : d.to_slice.length = 32 := by simp
    rw [this]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  have hr := of_spec_eq (hk d.to_slice xc.signature hdl) h15
  split at hr
  · exact absurd hr (by simp)
  have e15 : Rsa.Spec.rsassaPkcs1v15VerifyUnprefixed (RsaVerify.octKey n e)
      (RsaVerify.oct d.to_slice.val) (RsaVerify.oct xc.signature.val) = .ok () := by
    simp only [RsaVerify.resultOf, Option.some.injEq] at hr
    exact hr.symm
  rw [show RsaVerify.oct d.to_slice.val = Sha2Hmac.Model.bytes (d.val.map Sha2Hmac.w8) by
      rw [RsaVerify.oct, Array.val_to_slice],
    hd] at e15
  exact ⟨sb, xb, cb, tb, rsa, n, e, sc, tc, xc, h1, h2, h3, h4, h5, h6, h7, e8, h9, h10, h12, h13,
    e15, h16, h17, h18, h19, e20, e21⟩

end AnonRpcTor.Proofs.Channel
