import TlsClientFloor.Proofs.Ecdh
import TlsClientFloor.Proofs.Record
import TlsClient.Proofs.Trust
import MlDsaVerify.Proofs.Correct
import Ed25519.Proofs.Ed25519Verify
import EccP256.Proofs.Vartime.Verdict
import EccP384.Proofs.Vartime.Verdict
import Sha2Hmac.Proofs.Hash512

/-!
# The floor's `Verifier`

Each scheme's check is its specification's, by the correctness theorems of rsa-verify,
ml-dsa-verify, ecc-25519, ecc-p256 and ecc-p384. Together they are x509-verify's `Sound`. P-256
signatures go through ecc-p256's variable-time verifier, which ecc-p256 proves returns the
constant-time verifier's result, so its theorem is the same specification's.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor
open X509.Spec X509.Spec.Der
open X509Verify

namespace TlsClientFloor.VerifyP

/-! ## RSA -/

/-- The modulus and exponent octets of an `RSAPublicKey`. -/
def rsaOctets (key : Slice Std.U8) : Result (Option (Slice Std.U8 × Slice Std.U8)) := do
  let r ← x509_verify.reader.Reader.only key _root_.x509_verify.der.SEQUENCE
  match r with
  | .Err _ => ok none
  | .Ok s =>
    let r ← x509_verify.signature.rsa_integers s.contents
    match r with
    | .Err _ => ok none
    | .Ok ne => ok (some ne)

/-- One step of both sides of `rsa_key_eq`. -/
macro "bind_steps" : tactic => `(tactic| simp only [bind_ok, uncurry_apply_pair, bind_tc_eq,
  Aeneas.Std.bind_assoc, TlsClient.MessageP.branch_ok, TlsClient.MessageP.branch_err,
  TlsClient.MessageP.residual_err, tls_client_floor.core.result.Result.ok,
  tls_client_floor.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
  tls_client_floor.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual])

/-- `rsa_key` reads them and builds rsa-verify's key. -/
theorem rsa_key_eq (key : Slice Std.U8) : verify.rsa_key key = (do
    let o ← rsaOctets key
    match o with
    | none => ok none
    | some (n, e) =>
      let r ← rsa_verify.public_key.PublicKey.new n e
      tls_client_floor.core.result.Result.ok r) := by
  unfold verify.rsa_key rsaOctets x509_verify.signature.rsa_integers
  unfold tls_client_floor.x509_verify.der.SEQUENCE
  bind_steps
  congr 1; funext x
  cases x with
  | Err x => bind_steps
  | Ok s =>
    bind_steps
    congr 1; funext r
    congr 1; funext x
    obtain ⟨x, r⟩ := x
    cases x with
    | Err x => bind_steps
    | Ok n =>
      bind_steps
      congr 1; funext x
      obtain ⟨x, r⟩ := x
      cases x with
      | Err x => bind_steps
      | Ok d =>
        bind_steps
        congr 1; funext x
        cases x <;> bind_steps

theorem bind_ok_inv {α β : Type} {x : Except X509.Spec.Error α} {f : α → Except X509.Spec.Error β}
    {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem rsaOctets_spec (key : Slice Std.U8) (r : Rsa.Spec.PublicKey)
    (h : rsaPublicKey (bytes key.val) = .ok r) :
    rsaOctets key ⦃ o => ∃ n e, o = some (n, e) ∧ RsaVerify.octKey n e = r ⦄ := by
  rw [rsaPublicKey_eq] at h
  obtain ⟨⟨i, j⟩, h1, h2⟩ := bind_ok_inv h
  simp only [parseAll_eq, parser_bind, parser_lift] at h1
  obtain ⟨⟨v, rest⟩, h3, h4⟩ := bind_ok_inv h1
  obtain ⟨⟨s, rest'⟩, h5, h6⟩ := bind_ok_inv h3
  obtain ⟨w, h7, h8⟩ := bind_ok_inv h6
  cases h8
  simp only at h4
  split at h4
  swap
  · cases h4
  rename_i hr
  cases h4
  subst hr
  unfold rsaOctets
  refine WP.spec_bind (only_spec key _root_.x509_verify.der.SEQUENCE tag_SEQUENCE) ?_
  intro x hx
  rw [parseAll_eq, h5, cert_bind_ok] at hx
  simp only [ite_true] at hx
  cases x with
  | Err e => exact hx.elim
  | Ok e =>
    obtain ⟨⟨rfl, _⟩, _⟩ := hx
    refine WP.spec_bind (rsa_integers_spec e.contents) ?_
    intro y hy
    rw [parseAll_eq] at hy
    rw [show (elt e).contents = bytes e.contents.val from rfl] at h7
    rw [h7] at hy
    cases y with
    | Err e => exact hy.elim
    | Ok ne =>
      obtain ⟨n, d⟩ := ne
      obtain ⟨hn, hd⟩ := hy
      simp only [WP.spec_ok]
      refine ⟨n, d, rfl, ?_⟩
      simp only at hn hd
      unfold toKey Rsa.Spec.Asn1.RSAPublicKey.toPublicKey at h2
      simp only at h2
      by_cases hneg : i < 0 ∨ j < 0
      · rw [ite_eq_left hneg] at h2; cases h2
      · rw [ite_eq_right hneg] at h2
        simp only [not_or] at hneg
        cases h2
        rw [RsaVerify.octKey_eq, decodeInteger_osn hn hneg.1, decodeInteger_osn hd hneg.2]

/-- A hash the profile accepts for RSA. -/
def Accepted (h : rsa_verify.hash_id.HashId) : Prop := rsaHashAllowed (RsaVerify.idS h) = true

theorem hash_of {h : rsa_verify.hash_id.HashId} (ha : Accepted h) :
    ∃ H, (RsaVerify.idS h).hash? = some H := by
  cases h <;> first
    | exact ⟨_, rfl⟩
    | (exfalso; revert ha; simp [Accepted, RsaVerify.idS, rsaHashAllowed])

theorem output_len_of {h : rsa_verify.hash_id.HashId} (ha : Accepted h) :
    ∃ len, rsa_verify.hash_id.HashId.output_len h = ok len ∧
      len.val = rsaHashLen (RsaVerify.idS h) := by
  cases h <;> first
    | exact ⟨_, rfl, rfl⟩
    | (exfalso; revert ha; simp [Accepted, RsaVerify.idS, rsaHashAllowed])

/-- rsa-verify's answer, as the specification's. -/
theorem is_ok_spec (x : core.result.Result Unit rsa_verify.verify.Refusal)
    (v : Except Rsa.Spec.Refusal Unit) (hx : RsaVerify.resultOf x = some v) :
    core.result.Result.is_ok x ⦃ b =>
      b = match (generalizing := false) v with | .ok () => true | .error _ => false ⦄ := by
  cases x with
  | Ok u => cases hx; simp [core.result.Result.is_ok, WP.spec_ok]
  | Err q =>
    simp only [RsaVerify.resultOf] at hx
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp [core.result.Result.is_ok, WP.spec_ok]

theorem rsa_pss_spec (key : Slice Std.U8) (s : rsa_verify.tls.PssScheme) (ha : Accepted s.hash)
    (message sig : Slice Std.U8)
    (hk : ∃ r, rsaPublicKey (bytes key.val) = .ok r ∧ rsaKeyAllowed r = true) :
    verify.rsa_pss key s message sig ⦃ b => b = rsaValid (pssScheme (RsaVerify.idS s.hash))
      (bytes key.val) (bytes message.val) (bytes sig.val) ⦄ := by
  obtain ⟨r, hr, hpol⟩ := hk
  obtain ⟨H, hH⟩ := hash_of ha
  have hbits : ¬ 8192 < r.modBits := by
    simp only [rsaKeyAllowed, decide_eq_true_eq] at hpol; omega
  unfold verify.rsa_pss rsaValid
  simp only [hr]
  rw [rsa_key_eq]
  obtain ⟨_, ho, n, e, rfl, rfl⟩ := spec_returns (rsaOctets_spec key r hr)
  rw [ho]
  simp only [bind_ok, uncurry_apply_pair]
  obtain ⟨k, hk, hs⟩ := spec_returns (RsaVerify.verify_pss_correct n e)
  rw [hk, bind_ok]
  cases k with
  | Err x =>
    simp [tls_client_floor.core.result.Result.ok, WP.spec_ok, pssScheme, rsaVerifies,
      Rsa.Spec.X509.PssParamsId.toParams, hH, hs]
  | Ok k =>
    simp only [tls_client_floor.core.result.Result.ok, bind_ok, uncurry_apply_pair]
    obtain ⟨len, hl, hlen⟩ := output_len_of ha
    unfold rsa_verify.tls.PssScheme.verify rsa_verify.tls.PssScheme.params
    rw [hl]
    simp only [bind_ok, uncurry_apply_pair]
    refine WP.spec_bind (hs () ⟨s.hash, s.hash, len⟩ message sig) ?_
    intro x hx
    simp only [hH] at hx
    rw [ite_eq_right (by tauto)] at hx
    have := is_ok_spec x _ hx
    simp only [RsaVerify.paramsOf, hlen, oct_eq] at this
    simp only [pssScheme, rsaVerifies, Rsa.Spec.X509.PssParamsId.toParams, hH, Option.bind_some,
      Option.map_some]
    exact this

theorem rsa_pkcs1_spec (key : Slice Std.U8) (s : rsa_verify.tls.Pkcs1Scheme) (ha : Accepted s.hash)
    (message sig : Slice Std.U8)
    (hk : ∃ r, rsaPublicKey (bytes key.val) = .ok r ∧ rsaKeyAllowed r = true) :
    verify.rsa_pkcs1 key s message sig ⦃ b => b = rsaValid (.pkcs1v15 (RsaVerify.idS s.hash))
      (bytes key.val) (bytes message.val) (bytes sig.val) ⦄ := by
  obtain ⟨r, hr, hpol⟩ := hk
  obtain ⟨H, hH⟩ := hash_of ha
  have hbits : ¬ 8192 < r.modBits := by
    simp only [rsaKeyAllowed, decide_eq_true_eq] at hpol; omega
  unfold verify.rsa_pkcs1 rsaValid
  simp only [hr]
  rw [rsa_key_eq]
  obtain ⟨_, ho, n, e, rfl, rfl⟩ := spec_returns (rsaOctets_spec key r hr)
  rw [ho]
  simp only [bind_ok, uncurry_apply_pair]
  obtain ⟨k, hk, hs⟩ := spec_returns (RsaVerify.verify_pkcs1v15_correct n e)
  rw [hk, bind_ok]
  cases k with
  | Err x =>
    simp [tls_client_floor.core.result.Result.ok, WP.spec_ok, rsaVerifies, hH, hs]
  | Ok k =>
    simp only [tls_client_floor.core.result.Result.ok, bind_ok, uncurry_apply_pair]
    unfold rsa_verify.tls.Pkcs1Scheme.verify
    refine WP.spec_bind (hs () s.hash message sig) ?_
    intro x hx
    simp only [hH] at hx
    rw [ite_eq_right (by tauto)] at hx
    have := is_ok_spec x _ hx
    simp only [oct_eq] at this
    simp only [rsaVerifies, hH]
    exact this

/-! ## Ed25519 -/

theorem w8_bytes (l : List Std.U8) : l.map ecc_25519.w8 = bytes l :=
  List.map_congr_left fun b _ => by
    rw [← ed25519.w8_eq, ← UInt8.toNat_inj, Sha2Hmac.w8_toNat, byte_toNat]

theorem sha512_eq (m : Bytes) : ed25519.sha512L m = sha512 m := rfl

theorem ed25519_spec (key message sig : Slice Std.U8) (hk : (bytes key.val).length = 32)
    (hlen : message.length + sig.length ≤ Usize.max) :
    verify.ed25519 key message sig ⦃ b =>
      b = Ecc.Spec.Ed25519.verify sha512 (bytes key.val) (bytes message.val) (bytes sig.val) ⦄ := by
  unfold verify.ed25519
  obtain ⟨k, hk', hkv⟩ := try_from_ok 32#usize key (by simpa [bytes] using hk)
  rw [hk', bind_ok]
  by_cases hs : sig.length = (64#usize : Std.Usize).val
  · obtain ⟨s, hs', hsv⟩ := try_from_ok 64#usize sig hs
    rw [hs', bind_ok]
    simp only
    have hmax : Usize.max < 2 ^ 64 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
    have hsl : sig.length = 64 := hs
    refine WP.spec_bind (ed25519.verify_spec k message s (by omega)) ?_
    intro r hr
    rw [show ecc_25519.octets k = bytes key.val by unfold ecc_25519.octets; rw [hkv, w8_bytes],
      show ecc_25519.octets s = bytes sig.val by unfold ecc_25519.octets; rw [hsv, w8_bytes],
      show ed25519.sOctets message = bytes message.val from w8_bytes _,
      show ed25519.sha512L = sha512 from rfl] at hr
    cases r with
    | Ok u => simp only [core.result.Result.is_ok, WP.spec_ok]; exact (hr.mp rfl).symm
    | Err e =>
      simp only [core.result.Result.is_ok, WP.spec_ok]
      symm
      rw [← Bool.not_eq_true]
      intro h; cases hr.mpr h
  · obtain ⟨e, he⟩ := try_from_err 64#usize sig hs
    rw [he, bind_ok]
    simp only [WP.spec_ok]
    unfold Ecc.Spec.Ed25519.verify
    have : (bytes sig.val).length ≠ 64 := by simpa [bytes] using hs
    have : (bytes sig.val).length ≠ 2 * Ecc.Spec.Ed25519.octets := this
    rw [ite_eq_left (by simp only [ne_eq, this, not_false_eq_true, or_true])]

/-! ## ML-DSA -/

theorem bytesOf_eq (l : List Std.U8) : MlDsaVerify.bytesOf l = bytes l :=
  List.map_congr_left fun b _ => by
    rw [← UInt8.toNat_inj, byte_toNat, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt b.hBounds

/-- The specification's parameter set. -/
def specSet : ml_dsa_verify.params.ParameterSet → MlDsaSet
  | .MlDsa44 => .mlDsa44
  | .MlDsa65 => .mlDsa65
  | .MlDsa87 => .mlDsa87

theorem ml_dsa_eq (set : ml_dsa_verify.params.ParameterSet) (key message sig : Slice Std.U8) :
    verify.ml_dsa set key message sig = MlDsaVerify.accepts set key fun k =>
      ml_dsa_verify.verify.VerifyingKey.verify k message
        (Array.to_slice (Std.Array.empty Std.U8)) sig := by
  unfold verify.ml_dsa MlDsaVerify.accepts
  congr 1; funext d
  cases d with
  | Err e => rfl
  | Ok k =>
    simp only [lift, bind_ok, uncurry_apply_pair]
    congr 1; funext r
    cases r <;> rfl

/-- ML-DSA with the empty context. -/
theorem ml_dsa_spec (set : ml_dsa_verify.params.ParameterSet) (key message sig : Slice Std.U8) :
    verify.ml_dsa set key message sig ⦃ b =>
      b = mlDsaVerify (specSet set) (bytes key.val) (bytes message.val) (bytes sig.val) ⦄ := by
  rw [ml_dsa_eq]
  refine WP.spec_mono (MlDsaVerify.verify_correct set key message _ sig) ?_
  intro b hb
  have hset : MlDsaVerify.psSpec set = (specSet set).params := by cases set <;> rfl
  have h := hb.1
  rw [bytesOf_eq, bytesOf_eq, bytesOf_eq, hset] at h
  rw [show MlDsaVerify.bytesOf (Array.to_slice (Std.Array.empty Std.U8)).val = []
    by simp [Std.Array.empty, Array.val_to_slice, MlDsaVerify.bytesOf]] at h
  unfold mlDsaVerify
  generalize MlDsa.Spec.VerifyWith .profile (specSet set).params (bytes key.val)
    (bytes message.val) (bytes sig.val) [] = x at h
  have hp : (pure true : MlDsa.Spec.Sampled Bool) = ExceptT.mk (some (.ok true)) := rfl
  rw [hp] at h
  rcases x with _ | (e | v)
  · cases b
    · rfl
    · exact nomatch h.mp rfl
  · cases b
    · rfl
    · exact nomatch h.mp rfl
  · cases b <;> cases v
    · rfl
    · exact h.mpr rfl
    · exact nomatch h.mp rfl
    · rfl

/-! ## ECDSA -/

theorem hash_bytes (l : List Std.U8) : l.map Sha2Hmac.w8 = bytes l :=
  List.map_congr_left fun b _ => by rw [← UInt8.toNat_inj, Sha2Hmac.w8_toNat, byte_toNat]

theorem sha256_bytes (message : Slice Std.U8) :
    sha2_hmac.sha256.sha256 message ⦃ d => bytes (Array.to_slice d).val =
      sha256 (bytes message.val) ⦄ := by
  refine WP.spec_mono (Sha2Hmac.C256.sha256_spec message) ?_
  intro d hd
  rw [Array.val_to_slice]
  rw [hash_bytes, hash_bytes] at hd
  unfold sha256 toByteArray ofByteArray
  change _ = (Sha2.Spec.Bytes.sha256 (Sha2Hmac.Model.bytes (bytes message.val))).data.toList
  rw [← hd]
  simp [Sha2Hmac.Model.bytes]

theorem sha384_bytes (message : Slice Std.U8) :
    sha2_hmac.sha512.sha384 message ⦃ d => bytes (Array.to_slice d).val =
      sha384 (bytes message.val) ⦄ := by
  refine WP.spec_mono (Sha2Hmac.C512.sha384_spec message) ?_
  intro d hd
  rw [Array.val_to_slice]
  rw [hash_bytes, hash_bytes] at hd
  unfold sha384 toByteArray ofByteArray
  change _ = (Sha2.Spec.Bytes.sha384 (Sha2Hmac.Model.bytes (bytes message.val))).data.toList
  rw [← hd]
  simp [Sha2Hmac.Model.bytes]

/-- The hash a `Digest` stands for. -/
def hashOf : verify.Digest → Bytes → Bytes
  | .Sha256 => sha256
  | .Sha384 => sha384

theorem field_bytes (s : Slice Std.U8) : ecc_field.toBytes s = bytes s.val := bytesOf_eq s.val

theorem ecdsa_p256_eq (key message sig : Slice Std.U8) (digest : verify.Digest) :
    ∃ d : Slice Std.U8, bytes d.val = hashOf digest (bytes message.val) ∧
      verify.ecdsa_p256 key digest message sig =
        ecc_p256.vartime.verdict key d (ecc_p256.ecdsa.Signature.from_der sig) := by
  obtain ⟨s, hs, -⟩ := spec_returns (ecc_p256.from_der_spec sig)
  unfold verify.ecdsa_p256 ecc_p256.vartime.verdict
  cases digest
  case Sha256 =>
    obtain ⟨d, hd, hb⟩ := spec_returns (sha256_bytes message)
    refine ⟨_, hb, ?_⟩
    congr 1; funext q
    rw [hs, hd]
    simp only [lift, bind_ok, uncurry_apply_pair]
    cases q <;> cases s <;> try rfl
    simp only
    congr 1; funext r
    cases r <;> rfl
  case Sha384 =>
    obtain ⟨d, hd, hb⟩ := spec_returns (sha384_bytes message)
    refine ⟨_, hb, ?_⟩
    congr 1; funext q
    rw [hs, hd]
    simp only [lift, bind_ok, uncurry_apply_pair]
    cases q <;> cases s <;> try rfl
    simp only
    congr 1; funext r
    cases r <;> rfl

theorem ecdsa_p256_spec (key message sig : Slice Std.U8) (digest : verify.Digest) :
    verify.ecdsa_p256 key digest message sig ⦃ b => b = ecdsaValid .p256 (hashOf digest)
      (bytes key.val) (bytes message.val) (bytes sig.val) ⦄ := by
  obtain ⟨d, hd, h⟩ := ecdsa_p256_eq key message sig digest
  rw [h]
  refine WP.spec_mono (ecc_p256.vartime.verify_der_spec key d sig) ?_
  rintro _ rfl
  rw [field_bytes, field_bytes, field_bytes, hd]
  unfold ecc_p256.specVerdict ecdsaValid
  cases Ecc.Spec.Der.decodeSignature? (bytes sig.val) <;> rfl

theorem ecdsa_p384_eq (key message sig : Slice Std.U8) (digest : verify.Digest) :
    ∃ d : Slice Std.U8, bytes d.val = hashOf digest (bytes message.val) ∧
      verify.ecdsa_p384 key digest message sig =
        ecc_p384.vartime.verdict key d (ecc_p384.ecdsa.Signature.from_der sig) := by
  obtain ⟨s, hs, -⟩ := spec_returns (ecc_p384.from_der_spec sig)
  unfold verify.ecdsa_p384 ecc_p384.vartime.verdict
  cases digest
  case Sha256 =>
    obtain ⟨d, hd, hb⟩ := spec_returns (sha256_bytes message)
    refine ⟨_, hb, ?_⟩
    congr 1; funext q
    rw [hs, hd]
    simp only [lift, bind_ok, uncurry_apply_pair]
    cases q <;> cases s <;> try rfl
    simp only
    congr 1; funext r
    cases r <;> rfl
  case Sha384 =>
    obtain ⟨d, hd, hb⟩ := spec_returns (sha384_bytes message)
    refine ⟨_, hb, ?_⟩
    congr 1; funext q
    rw [hs, hd]
    simp only [lift, bind_ok, uncurry_apply_pair]
    cases q <;> cases s <;> try rfl
    simp only
    congr 1; funext r
    cases r <;> rfl

theorem ecdsa_p384_spec (key message sig : Slice Std.U8) (digest : verify.Digest) :
    verify.ecdsa_p384 key digest message sig ⦃ b => b = ecdsaValid .p384 (hashOf digest)
      (bytes key.val) (bytes message.val) (bytes sig.val) ⦄ := by
  obtain ⟨d, hd, h⟩ := ecdsa_p384_eq key message sig digest
  rw [h]
  refine WP.spec_mono (ecc_p384.vartime.verify_der_spec key d sig) ?_
  rintro _ rfl
  rw [field_bytes, field_bytes, field_bytes, hd]
  unfold ecc_p384.specVerdict ecdsaValid
  cases Ecc.Spec.Der.decodeSignature? (bytes sig.val) <;> rfl

/-! ## The verifier -/

/-- **The floor's `Verifier` is sound:** each scheme's answer is its specification's. -/
theorem sound {E : Type} (p : Floor E) :
    Sound (tls_client_floor.Floor.Insts.X509_verifySignatureVerifier E) p := by
  intro scheme key message sig hk hlen
  change tls_client_floor.Floor.Insts.X509_verifySignatureVerifier.verify p scheme key message sig
    ⦃ _ ⦄
  unfold tls_client_floor.Floor.Insts.X509_verifySignatureVerifier.verify
  cases scheme <;> simp only [tls_client_floor.rsa_verify.tls.RSA_PKCS1_SHA256,
    tls_client_floor.rsa_verify.tls.RSA_PKCS1_SHA384,
    tls_client_floor.rsa_verify.tls.RSA_PKCS1_SHA512,
    tls_client_floor.rsa_verify.tls.RSA_PSS_RSAE_SHA256,
    tls_client_floor.rsa_verify.tls.RSA_PSS_RSAE_SHA384,
    tls_client_floor.rsa_verify.tls.RSA_PSS_RSAE_SHA512, bind_ok, uncurry_apply_pair]
  case EcdsaP256Sha256 => exact ecdsa_p256_spec key message sig .Sha256
  case EcdsaP256Sha384 => exact ecdsa_p256_spec key message sig .Sha384
  case EcdsaP384Sha256 => exact ecdsa_p384_spec key message sig .Sha256
  case EcdsaP384Sha384 => exact ecdsa_p384_spec key message sig .Sha384
  case Ed25519 => exact ed25519_spec key message sig hk hlen
  case RsaPkcs1Sha256 =>
    have hh : _root_.rsa_verify.tls.RSA_PKCS1_SHA256.hash = .Sha256 := by
      unfold _root_.rsa_verify.tls.RSA_PKCS1_SHA256; rfl
    have h := rsa_pkcs1_spec key _root_.rsa_verify.tls.RSA_PKCS1_SHA256 (by rw [hh]; rfl) message
      sig hk
    rw [hh] at h; exact h
  case RsaPkcs1Sha384 =>
    have hh : _root_.rsa_verify.tls.RSA_PKCS1_SHA384.hash = .Sha384 := by
      unfold _root_.rsa_verify.tls.RSA_PKCS1_SHA384; rfl
    have h := rsa_pkcs1_spec key _root_.rsa_verify.tls.RSA_PKCS1_SHA384 (by rw [hh]; rfl) message
      sig hk
    rw [hh] at h; exact h
  case RsaPkcs1Sha512 =>
    have hh : _root_.rsa_verify.tls.RSA_PKCS1_SHA512.hash = .Sha512 := by
      unfold _root_.rsa_verify.tls.RSA_PKCS1_SHA512; rfl
    have h := rsa_pkcs1_spec key _root_.rsa_verify.tls.RSA_PKCS1_SHA512 (by rw [hh]; rfl) message
      sig hk
    rw [hh] at h; exact h
  case RsaPssSha256 =>
    have hh : _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA256.hash = .Sha256 := by
      unfold _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA256; rfl
    have h := rsa_pss_spec key _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA256 (by rw [hh]; rfl) message
      sig hk
    rw [hh] at h; exact h
  case RsaPssSha384 =>
    have hh : _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA384.hash = .Sha384 := by
      unfold _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA384; rfl
    have h := rsa_pss_spec key _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA384 (by rw [hh]; rfl) message
      sig hk
    rw [hh] at h; exact h
  case RsaPssSha512 =>
    have hh : _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA512.hash = .Sha512 := by
      unfold _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA512; rfl
    have h := rsa_pss_spec key _root_.rsa_verify.tls.RSA_PSS_RSAE_SHA512 (by rw [hh]; rfl) message
      sig hk
    rw [hh] at h; exact h
  case MlDsa44 => exact ml_dsa_spec .MlDsa44 key message sig
  case MlDsa65 => exact ml_dsa_spec .MlDsa65 key message sig
  case MlDsa87 => exact ml_dsa_spec .MlDsa87 key message sig

end TlsClientFloor.VerifyP
