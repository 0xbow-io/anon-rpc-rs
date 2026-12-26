/-
`certified` (`src/onion/inner.rs`), which reads the descriptor-signing-key-cert of rend-spec-v3
section 2.4 and the intro-point certs of section 2.5.2.2. Any keys it accepts are the cert's own
keys. Under cert-spec section 2.1 (`Spec.Cert.parseEd`) the octets parse as an Ed25519 cert of
the expected type, with key type 1 (an Ed25519 key) and a signed-with-ed25519-key extension. The
subject is the certified key, and the signer is that extension's key. `Outer::verify` checks the
signature on this same octet string under `blinded_key`, so `blinded_key` is the key that signed
the cert (`OnionOuter.verify_spec`).
-/
import AnonRpcTor.Proofs.Cert

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.OnionCertified

open AnonRpcTor.Spec AnonRpcTor.Proofs AnonRpcTor.Proofs.Cert

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (x >>= f) = ok y → ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => intro h; exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp
  | div => simp

theorem of_spec {α : Type} {x : Result α} {P : α → Prop} {a : α} (h : x ⦃ P ⦄) (hx : x = ok a) :
    P a := by
  subst hx; simpa [WP.spec_ok] using h

/-- What `certified` accepts is a cert-spec section 2.1 Ed25519 cert of the type it asks for,
with an Ed25519 certified key and a signing key: the subject is the certified key and the signer
the signing key. -/
theorem certified_ok (bytes : Slice Std.U8) (t : cert.CertType) (c : onion.inner.Certified)
    (h : onion.inner.certified bytes t = ok (.Ok c)) :
    ∃ e, Spec.Cert.parseEd (nats bytes.val) = .ok e ∧ e.certType = typeNum t ∧ e.keyType = 1 ∧
      e.signedWith = some (nats c.signer.val) ∧ e.certified = nats c.subject.val := by
  unfold onion.inner.certified at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hp := (of_spec (ed_parse_spec bytes) hr).1
  cases r with
  | Err _ => simp at h
  | Ok ec =>
    simp only at h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    have ht := of_spec (of_type_spec ec t) hr1
    split_ifs at ht with hty
    · subst ht
      simp only at h
      cases hs : ec.signed_with with
      | none =>
        simp [hs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | some k =>
        simp only [hs, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok] at h
        split_ifs at h with hk
        · simp at h
        · obtain ⟨r3, _, h⟩ := bind_ok_inv h
          obtain ⟨cf, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨i, _, h⟩ := bind_ok_inv h
            simp only [ok.injEq, core.result.Result.Ok.injEq] at h
            subst h
            have hk1 : ec.key_type.val = 1 := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hk
              rw [hk]; simp [onion.inner.ED25519_KEY_TYPE]
            refine ⟨_, hp.symm, ?_⟩
            simp [edView, hty, hk1, hs]
          · rename_i res _
            cases res with
            | Ok v => cases v
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at h
    · subst ht; simp at h

end AnonRpcTor.Proofs.OnionCertified
