/-
`Outer::verify` (`src/onion/desc.rs`) against rend-spec-v3's outer document checks
(`Spec.OnionDesc.outerOk`, section 2.4): it returns the verified outer document exactly when the
descriptor signing key's Ed25519 signature over `"Tor onion service descriptor sig v3"` and the
signed text verifies, and the blinded key's signature on the descriptor-signing-key-cert verifies.
Ed25519 is the ed25519 crate's `verify_strict`, which its package proves is
`Ecc.Spec.Ed25519.verifyStellar` (`ed25519.verify_strict_spec`). The certificate parse is
`Proofs.Cert.ed_parse_spec`.

The cert is checked with `now` set to its own `expires_s`, so this function never refuses an
expired cert. The hypotheses are the limits the crates' own theorems take: the signed message
must fit in a `Vec`, and each Ed25519 message and its 64 octets of signature in a `u64` length.
-/
import AnonRpcTor.Proofs.Cert
import AnonRpcTor.Proofs.Cell
import AnonRpcTor.Proofs.OnionAddress
import AnonRpcTor.Spec.OnionDesc
import Ed25519.Proofs.Ed25519Strict

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.OnionOuter

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open AnonRpcTor.Spec AnonRpcTor.Proofs AnonRpcTor.Proofs.OnionAddress AnonRpcTor.Proofs.Cert

theorem w8_val (x : Std.U8) : (ecc_25519.w8 x).toNat = x.val := rfl

theorem w8_eq (x : Std.U8) : ecc_25519.w8 x = UInt8.ofNat x.val := by
  apply UInt8.toNat_inj.mp
  rw [w8_val, UInt8.toNat_ofNat']
  have := x.hBounds
  simp [UScalarTy.numBits] at this
  omega

theorem map_w8 (l : List Std.U8) : l.map ecc_25519.w8 = (nats l).map UInt8.ofNat := by
  simp only [nats, List.map_map]
  exact List.map_congr_left (fun x _ => w8_eq x)

/-- The crate's Ed25519 check as the specification's. -/
theorem verifyStellar_eq (pk : Array Std.U8 32#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 64#usize) :
    Ecc.Spec.Ed25519.verifyStellar ed25519.sha512L (ecc_25519.octets pk) (ed25519.sOctets m)
      (ecc_25519.octets sig) = OnionDesc.edVerify (nats pk.val) (nats m.val) (nats sig.val) := by
  unfold OnionDesc.edVerify ecc_25519.octets ed25519.sOctets
  rw [map_w8, map_w8, map_w8]
  rfl

@[step] theorem verify_strict_spec (pk : Array Std.U8 32#usize) (m : Slice Std.U8)
    (sig : Array Std.U8 64#usize) (hm : m.length + 64 < 2 ^ 64) :
    ed25519.verify_strict pk m sig ⦃ r =>
      (r = .Ok () ↔ OnionDesc.edVerify (nats pk.val) (nats m.val) (nats sig.val) = true) ⦄ := by
  apply WP.spec_mono (ed25519.verify_strict_spec pk m sig hm)
  intro r hr
  rw [← verifyStellar_eq]
  exact hr


/-- A parsed certificate's signed octets are part of the input. -/
theorem parseEd_signed_le (b : List Nat) (e : Spec.Cert.EdCert) (h : Spec.Cert.parseEd b = .ok e) :
    e.signed.length ≤ b.length := by
  unfold Spec.Cert.parseEd at h
  repeat' (split at h)
  all_goals first
    | (simp at h; done)
    | (injection h with h; subst h; simp)

/-- The cert check the closure runs: the blinded key's signature on the certificate. -/
theorem cert_closure_spec (self : onion.desc.Outer) (c : cert.EdCert)
    (hm : c.signed.length + 64 < 2 ^ 64) :
    onion.desc.Outer.verify.closure.Insts.CoreOpsFunctionFnOnceTupleEdCertBool.call_once self c
      ⦃ b => b = OnionDesc.edVerify (nats self.blinded_key.val) (nats c.signed.val)
        (nats c.signature.val) ⦄ := by
  unfold onion.desc.Outer.verify.closure.Insts.CoreOpsFunctionFnOnceTupleEdCertBool.call_once
  step with expires_s_spec c as ⟨i, hi⟩
  rw [verify_eq, if_neg (by omega)]
  have h := verify_strict_spec self.blinded_key c.signed c.signature hm
  obtain ⟨r, hx'⟩ : ∃ r, ed25519.verify_strict self.blinded_key c.signed c.signature = ok r := by
    cases hx : ed25519.verify_strict self.blinded_key c.signed c.signature with
    | ret r => exact ⟨r, rfl⟩
    | vis e k => rw [hx] at h; simp [WP.spec_vis] at h
    | div => rw [hx] at h; simp [WP.spec_div] at h
  rw [hx'] at h
  have hr := (WP.spec_ok _).mp h
  simp only [hx', bind_ok]
  cases r with
    | Ok u =>
      cases u
      simp [core.result.Result.map_err, core.result.Result.is_ok, WP.spec_ok]
      exact hr.mp rfl
    | Err e =>
      simp only [core.result.Result.map_err,
        cert.EdCert.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorCertError,
        cert.EdCert.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorCertError.call_once, bind_ok,
        core.result.Result.is_ok, WP.spec_ok]
      simp
      have : ¬ OnionDesc.edVerify (nats self.blinded_key.val) (nats c.signed.val)
          (nats c.signature.val) = true := fun h => by have := hr.mpr h; cases this
      simp only [Bool.not_eq_true] at this
      exact this

theorem sig_prefix_val : nats onion.desc.SIGNATURE_PREFIX.val = OnionDesc.SIG_PREFIX := by
  unfold onion.desc.SIGNATURE_PREFIX; decide

theorem sig_prefix_length : onion.desc.SIGNATURE_PREFIX.length = 35 := by
  have := congrArg List.length sig_prefix_val
  simp only [nats, List.length_map] at this
  rw [Slice.length, this]; decide

/-- Section 2.4: `Outer::verify` returns the verified document exactly when both signatures
verify. -/
theorem verify_spec (self : onion.desc.Outer) (hv : 35 + self.signed.length ≤ Usize.max)
    (hs : self.signed.length + 99 < 2 ^ 64) (hc : self.cert.val.length + 64 < 2 ^ 64) :
    onion.desc.Outer.verify self ⦃ r => r.isSome = OnionDesc.outerOk (nats self.signing_key.val)
      (nats self.blinded_key.val) (nats self.cert.val) (nats self.signed.val)
      (nats self.signature.val) ⦄ := by
  unfold onion.desc.Outer.verify
  step with ed_parse_spec as ⟨r, hr, _⟩
  have hr' : edView r = Spec.Cert.parseEd (nats self.cert.val) := by
    rw [hr]; simp [alloc.vec.Vec.deref]
  have hcert : ∃ cok, core.result.Result.is_ok_and
      onion.desc.Outer.verify.closure.Insts.CoreOpsFunctionFnOnceTupleEdCertBool r self = ok cok ∧
      cok = OnionDesc.certOk (nats self.blinded_key.val) (nats self.cert.val) := by
    cases r with
    | Ok c =>
      have hp : Spec.Cert.parseEd (nats self.cert.val) = edView (.Ok c) := by
        rw [← hr']
      have hle := parseEd_signed_le _ _ hp
      simp only [edView, nats, List.length_map] at hle
      have h := cert_closure_spec self c (by simp [Slice.length]; omega)
      refine ⟨_, eq_ok_of_spec h, ?_⟩
      unfold OnionDesc.certOk
      rw [hp]
      rfl
    | Err e =>
      refine ⟨false, rfl, ?_⟩
      unfold OnionDesc.certOk
      have hp : Spec.Cert.parseEd (nats self.cert.val) = .error (errView e) := by
        rw [← hr']; rfl
      rw [hp]
  obtain ⟨cok, hcok, hcv⟩ := hcert
  rw [hcok, bind_ok]
  step with extend_from_slice_spec (alloc.vec.Vec.new Std.U8) onion.desc.SIGNATURE_PREFIX (by
    simp only [alloc.vec.Vec.length, alloc.vec.Vec.new, sig_prefix_length]
    simp [Slice.length] at hv ⊢; omega) as ⟨m0, hm0⟩
  step with as_bytes_spec' as ⟨sb, hsb⟩
  have hm0l : m0.length = 35 := by
    have := sig_prefix_length
    simp only [alloc.vec.Vec.length, hm0, alloc.vec.Vec.new, List.length_append]
    simp [Slice.length] at this ⊢; omega
  step with extend_from_slice_spec m0 sb (by rw [hm0l, hsb]; omega) as ⟨m1, hm1⟩
  have hm1l : m1.length = 35 + self.signed.length := by
    simp only [alloc.vec.Vec.length, hm1, List.length_append] at hm0l ⊢
    rw [hm0l, hsb]
  step with verify_strict_spec self.signing_key (alloc.vec.Vec.deref m1) self.signature (by
    have := hm1l
    simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.length, Slice.length] at this hs ⊢; omega)
    as ⟨r1, hr1⟩
  have hmsg : nats (alloc.vec.Vec.deref m1).val = OnionDesc.SIG_PREFIX ++ nats self.signed.val := by
    simp only [alloc.vec.Vec.deref, hm1, hm0, hsb, alloc.vec.Vec.new]
    simp [nats, ← sig_prefix_val]
  rw [hmsg] at hr1
  unfold OnionDesc.outerOk
  rw [← hcv]
  cases r1 with
  | Ok u =>
    cases u
    have hsv := hr1.mp rfl
    rw [hsv]
    cases cok <;> simp [core.result.Result.is_ok, core.bool.Bool.then_some, WP.spec_ok]
  | Err e =>
    have hsv : OnionDesc.edVerify (nats self.signing_key.val)
        (OnionDesc.SIG_PREFIX ++ nats self.signed.val) (nats self.signature.val) = false := by
      cases h : OnionDesc.edVerify (nats self.signing_key.val)
          (OnionDesc.SIG_PREFIX ++ nats self.signed.val) (nats self.signature.val)
      · rfl
      · have := hr1.mpr h; cases this
    rw [hsv]
    cases cok <;> simp [core.result.Result.is_ok, core.bool.Bool.then_some, WP.spec_ok]

end AnonRpcTor.Proofs.OnionOuter
