/-
The CERTS check of `channel.rs` (`verify`) against tor-spec "Validating a relay's
certificates" (`tor-spec.md#validating`, section 4.2): the responder is accepted only when its
CERTS cell carries exactly one each of the IDENTITY_V_SIGNING (4), RSA_ID_X509 (2),
RSA_ID_V_IDENTITY (7) and SIGNING_V_TLS (5) certificates, the identity certificate is signed by
the Ed25519 identity it names, the RSA identity key signs the cross-certificate naming that same
Ed25519 identity, and the signing key signs a SIGNING_V_TLS certificate whose certified key is
the SHA-256 digest of the TLS certificate. `ChainHolds` states that chain over the
signature, digest and DER primitives the code calls, whatever they compute.
-/
import AnonRpcTor.Proofs.Cert

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Channel

open AnonRpcTor.Spec AnonRpcTor.Proofs

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (x >>= f) = ok y → ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => intro h; exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp
  | div => simp

theorem from_res_ne {T E E' : Type} (inst : core.convert.From E' E) (r : core.result.Result Never E)
    (x : T) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst r ≠
      ok (.Ok x) := by
  cases r with
  | Ok n => cases n
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    intro h
    cases hc : inst.from e <;> rw [hc] at h <;> simp at h

theorem branch_ok {T E : Type} {r : core.result.Result T E} {v : T} :
    core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v) ↔ r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem map_err_ok {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {r : core.result.Result T E} {x : O} {v : T} :
    core.result.Result.map_err inst r x = ok (.Ok v) ↔ r = .Ok v := by
  cases r with
  | Ok a => simp [core.result.Result.map_err]
  | Err e =>
    simp only [core.result.Result.map_err, reduceCtorEq, iff_false]
    intro h
    cases hc : inst.call_once x e <;> rw [hc] at h <;> simp at h

theorem arr_ne_false {N : Std.Usize} {a b : Array Std.U8 N} :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok false ↔ a = b := by
  simp only [core.array.equality.PartialEqArray.ne, array_u8_eq, bind_ok, ok.injEq]
  constructor
  · intro h; exact Std.Array.ext _ _ (by simpa using h)
  · intro h; subst h; simp

theorem shared_ne_false {N : Std.Usize} {a b : Array Std.U8 N} :
    core.cmp.impls.PartialEqShared.ne (Array.Insts.CoreCmpPartialEqArray N core.cmp.PartialEqU8)
      a b = ok false ↔ a = b := by
  simp only [core.cmp.impls.PartialEqShared.ne, Array.Insts.CoreCmpPartialEqArray]
  exact arr_ne_false

theorem of_type_ok {c c' : cert.EdCert} {t : cert.CertType}
    (h : cert.EdCert.of_type c t = ok (.Ok c')) : c' = c ∧ c.cert_type.val = Cert.typeNum t := by
  have hs := Cert.of_type_spec c t
  rw [h, WP.spec_ok] at hs
  split at hs <;> simp_all

theorem signer_none_ok {c : cert.EdCert} {k : Array Std.U8 32#usize}
    (h : cert.EdCert.signer c none = ok (.Ok k)) : c.signed_with = some k := by
  unfold cert.EdCert.signer at h
  cases hs : c.signed_with <;> simp_all

theorem signer_some_ok {c : cert.EdCert} {k k' : Array Std.U8 32#usize}
    (h : cert.EdCert.signer c (some k) = ok (.Ok k')) :
    c.signed_with = none ∨ c.signed_with = some k := by
  unfold cert.EdCert.signer at h
  cases hs : c.signed_with with
  | none => exact Or.inl rfl
  | some i =>
    right
    simp only [hs] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b
    · exact congrArg some ((shared_ne_false (N := 32#usize)).mp
        (by simpa [core.cmp.impls.PartialEqShared.ne, Array.Insts.CoreCmpPartialEqArray] using hb)).symm
    · simp at h

theorem ed_verify_ok {c : cert.EdCert} {s : Array Std.U8 32#usize} {now : Std.U64}
    {r : core.result.Result Unit cert.CertError}
    (h : cert.EdCert.verify c s now = ok r) (hr : r = .Ok ()) :
    ed25519.verify_strict s c.signed c.signature = ok (.Ok ()) := by
  rw [Cert.verify_eq] at h
  split at h
  · simp at h; subst h; simp at hr
  · obtain ⟨r', h1, h2⟩ := bind_ok_inv h
    subst hr
    rw [map_err_ok] at h2
    rw [h1, h2]

set_option hygiene false in
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    | (split at h)
    | (dsimp only at h))))

/-- The certificate chain tor-spec section 4.2 requires, for identities `ids` and the TLS
certificate digest `tls`, in four groups of conjuncts: exactly one of each certificate;
IDENTITY_V_SIGNING, self-signed by the Ed25519 identity it carries; the RSA identity key signing
the cross-certificate that names that Ed25519 identity; SIGNING_V_TLS, signed by the signing key
and certifying the TLS certificate's digest, with the RSA identity the SHA-1 of the DER key that
signed. -/
def ChainHolds (certs : link.Certs) (tls : Array Std.U8 32#usize) (ids : channel.RelayIds) :
    Prop :=
  ∃ (sb xb cb tb rsa n e : Slice Std.U8) (sc tc : cert.EdCert) (xc : cert.RsaCrossCert)
    (key : _root_.rsa_verify.public_key.PublicKey) (d : Array Std.U8 32#usize),
    link.Certs.only certs channel.CERT_TYPE_IDENTITY_V_SIGNING = ok (.Ok sb) ∧
    link.Certs.only certs channel.CERT_TYPE_RSA_ID_X509 = ok (.Ok xb) ∧
    link.Certs.only certs channel.CERT_TYPE_RSA_ID_V_IDENTITY = ok (.Ok cb) ∧
    link.Certs.only certs channel.CERT_TYPE_SIGNING_V_TLS = ok (.Ok tb) ∧
    cert.EdCert.parse sb = ok (.Ok sc) ∧ sc.cert_type.val = 4 ∧ sc.signed_with = some ids.ed_id ∧
    ed25519.verify_strict ids.ed_id sc.signed sc.signature = ok (.Ok ()) ∧
    channel.rsa_identity_key xb = ok (.Ok rsa) ∧ channel.rsa_numbers rsa = ok (.Ok (n, e)) ∧
    rsa_verify.public_key.PublicKey.new n e = ok (.Ok key) ∧
    cert.RsaCrossCert.parse cb = ok (.Ok xc) ∧ xc.ed25519_key = ids.ed_id ∧
    cert.RsaCrossCert.digest xc = ok d ∧
    rsa_verify.verify.verify_pkcs1v15_unprefixed key d.to_slice xc.signature = ok (.Ok ()) ∧
    cert.EdCert.parse tb = ok (.Ok tc) ∧ tc.cert_type.val = 5 ∧
    (tc.signed_with = none ∨ tc.signed_with = some sc.certified) ∧ tc.certified = tls ∧
    ed25519.verify_strict sc.certified tc.signed tc.signature = ok (.Ok ()) ∧
    sha1.sha1 rsa = ok ids.rsa_id

theorem verify_ok (certs : link.Certs) (target : channel.Target)
    (tls : Array Std.U8 32#usize) (now : Std.U64) (skew : channel.Skew) (ids : channel.RelayIds)
    (h : channel.verify certs target tls now skew = ok (.Ok ids)) : ChainHolds certs tls ids := by
  unfold channel.verify at h
  crunch
  all_goals (try (exact absurd h (from_res_ne _ _ _)))
  all_goals (try (simp at h; done))
  all_goals (try (simp only [↓reduceIte] at h))
  all_goals crunch
  all_goals (try (simp at h; done))
  all_goals (try (simp only [ok.injEq, core.result.Result.Ok.injEq] at h))
  all_goals (try (simp only [Bool.not_eq_true, lift, ok.injEq] at *))
  all_goals subst_vars
  all_goals (try (simp only [branch_ok] at *))
  all_goals subst_vars
  all_goals (try (simp only [map_err_ok] at *))
  all_goals subst_vars
  all_goals (obtain ⟨rfl, hty1⟩ :=
    of_type_ok ‹cert.EdCert.of_type _ cert.CertType.IdentityVSigning = ok (.Ok _)›)
  all_goals (obtain ⟨rfl, hty2⟩ :=
    of_type_ok ‹cert.EdCert.of_type _ cert.CertType.SigningVTlsCert = ok (.Ok _)›)
  all_goals (simp only [Cert.typeNum] at hty1 hty2)
  all_goals unfold ChainHolds
  all_goals (iterate 12 (apply Exists.intro))
  all_goals (repeat' apply And.intro)
  all_goals (try assumption)
  all_goals (try (exact (of_type_ok (by assumption)).2))
  all_goals (try (exact signer_none_ok (by assumption)))
  all_goals (try (exact signer_some_ok (by assumption)))
  all_goals (try (exact ed_verify_ok (by assumption) rfl))
  all_goals (try (exact (arr_ne_false.mp (by assumption))))
  all_goals (try (exact (shared_ne_false.mp (by assumption))))
  all_goals done

end AnonRpcTor.Proofs.Channel
