/-
The onion descriptor's second layer (`src/onion/inner.rs`) against rend-spec-v3 section 2.5.2.2
(`Spec.OnionInner`): `cert_verifies` and `certs_verify` check each certificate under the key it
names, and `edwards_y` is RFC 7748's map from the `ntor` key's `u` to the Edwards `y`.
-/
import AnonRpcTor.Spec.OnionInner
import AnonRpcTor.Proofs.OnionOuter
import AnonRpcTor.Proofs.OnionCertified
import Ecc25519.Proofs.Field
import Ecc25519.Proofs.EdwardsSpec

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.OnionInner

open AnonRpcTor.Spec AnonRpcTor.Spec.OnionInner AnonRpcTor.Proofs AnonRpcTor.Proofs.Cert

set_option linter.unusedSimpArgs false

/-- A parsed certificate's signed octets leave room for its 64-octet signature. -/
theorem parseEd_signed_add (b : List Nat) (e : Spec.Cert.EdCert) (h : Spec.Cert.parseEd b = .ok e) :
    e.signed.length + 64 ≤ b.length := by
  match b with
  | [] => simp [Spec.Cert.parseEd] at h
  | v :: r =>
    unfold Spec.Cert.parseEd at h
    simp only at h
    split_ifs at h with h1 h2
    split at h
    · cases h
    · rename_i sw tail hr
      have hl := readExts_len _ hr
      split_ifs at h with h3
      injection h with h; subst h
      simp at hl h3 ⊢; omega

/-- `cert_verifies` is `certVerifies`: the certificate parses, names its signer, and that key's
Ed25519 signature on it holds. Its expiry is not checked here. -/
theorem cert_verifies_spec (bytes : Slice Std.U8) :
    onion.inner.cert_verifies bytes ⦃ b => b = certVerifies (nats bytes.val) ⦄ := by
  unfold onion.inner.cert_verifies
  step with ed_parse_spec bytes as ⟨r, hr, _⟩
  unfold certVerifies
  rw [← hr]
  cases r with
  | Err e => simp [edView, WP.spec_ok]
  | Ok c =>
    simp only [edView]
    cases hs : c.signed_with with
    | none => simp [WP.spec_ok]
    | some k =>
      simp only [Option.map_some]
      have hle := parseEd_signed_add _ _ (hr.symm.trans (by simp [edView]) : Spec.Cert.parseEd
        (nats bytes.val) = .ok ⟨c.cert_type.val, c.expiration_hours.val, c.key_type.val,
          nats c.certified.val, c.signed_with.map (nats ·.val), nats c.signed.val,
          nats c.signature.val⟩)
      simp only [nats, List.length_map] at hle
      have hbl : bytes.val.length ≤ Usize.max := bytes.property
      have hm : c.signed.length + 64 < 2 ^ 64 := by
        have hU : Usize.max < 2 ^ 64 := by
          rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
        simp only [Slice.length]; omega
      step with expires_s_spec c as ⟨i, hi⟩
      rw [verify_eq, if_neg (by omega)]
      have h := OnionOuter.verify_strict_spec k c.signed c.signature hm
      obtain ⟨r, hx'⟩ : ∃ r, ed25519.verify_strict k c.signed c.signature = ok r := by
        cases hx : ed25519.verify_strict k c.signed c.signature with
        | ret r => exact ⟨r, rfl⟩
        | vis e k => rw [hx] at h; simp [WP.spec_vis] at h
        | div => rw [hx] at h; simp [WP.spec_div] at h
      rw [hx'] at h
      have hr2 := (WP.spec_ok _).mp h
      simp only [hx', bind_ok]
      cases r with
      | Ok u =>
        cases u
        simp [core.result.Result.map_err, core.result.Result.is_ok, WP.spec_ok]
        exact hr2.mp rfl
      | Err e =>
        simp only [core.result.Result.map_err,
          cert.EdCert.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorCertError,
          cert.EdCert.verify.closure.Insts.CoreOpsFunctionFnOnceTupleErrorCertError.call_once,
          bind_ok, core.result.Result.is_ok, WP.spec_ok]
        simp only [bind_tc_eq, bind_ok, WP.spec_ok]
        have : ¬ OnionDesc.edVerify (nats k.val) (nats c.signed.val)
            (nats c.signature.val) = true := fun h => by have := hr2.mpr h; cases this
        simp only [Bool.not_eq_true] at this
        exact this.symm

/-- `certs_verify` is true exactly when every collected certificate verifies. -/
theorem certs_verify_spec (self : onion.inner.Inner) :
    onion.inner.Inner.certs_verify self ⦃ b =>
      b = self.certs.val.all (fun c => certVerifies (nats c.val)) ⦄ := by
  unfold onion.inner.Inner.certs_verify onion.inner.Inner.certs_verify_loop
  refine loop.spec_decr_nat (fun i : Std.Usize => self.certs.val.length - i.val)
    (fun i => i.val ≤ self.certs.val.length ∧
      ∀ j < i.val, certVerifies (nats (self.certs.val[j]!).val) = true) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨hl, hall⟩
  unfold onion.inner.Inner.certs_verify_loop.body
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, bind_ok,
    Slice.getElem?_Usize_eq, alloc.vec.Vec.deref, Slice.from_val]
  by_cases hlt : i.val < self.certs.val.length
  · rw [List.getElem?_eq_getElem hlt]
    simp only
    step with cert_verifies_spec as ⟨b, hb⟩
    split
    · rename_i hbt
      have hil : i.val + 1 ≤ Usize.max := by have := self.certs.property; scalar_tac
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      by_cases e : j = i.val
      · subst e; rw [getElem!_pos self.certs.val i.val hlt]; simpa [Slice.from_val, hbt] using hb.symm
      · exact hall j (by omega)
    · rename_i hbf
      simp only [WP.spec_ok]
      symm
      rw [List.all_eq_false]
      refine ⟨_, List.getElem_mem hlt, ?_⟩
      simp only [Slice.from_val] at hb
      rw [← hb]; simpa using hbf
  · have he : i.val = self.certs.val.length := by omega
    rw [List.getElem?_eq_none_iff.mpr (show self.certs.val.length ≤ i.val by omega)]
    simp only [WP.spec_ok]
    symm
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := hall j (by omega)
    rwa [getElem!_pos self.certs.val j hj] at this


/-! ## The `ntor` key's Edwards form -/

theorem leInteger_nats (l : List Std.U8) :
    Ecc.Spec.Ed25519.leInteger ((nats l).map UInt8.ofNat) = _root_.ecc_25519.leL l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [nats, List.map_cons, List.map_map] at ih ⊢
    simp only [Ecc.Spec.Ed25519.leInteger, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [_root_.ecc_25519.leL, List.foldr_cons, Function.comp, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by scalar_tac)]

theorem nats_leOctets (out : Array Std.U8 32#usize) (v : Nat) (h : Ecc25519.leNat out = v) :
    nats out.val = (Ecc.Spec.Ed25519.leOctets v 32).map UInt8.toNat := by
  apply List.ext_getElem
  · simp [nats, Ecc.Spec.Ed25519.leOctets]
  · intro i h1 h2
    have hi : i < out.val.length := by simpa [nats] using h1
    simp only [nats, List.getElem_map, Ecc.Spec.Ed25519.leOctets, List.getElem_range,
      UInt8.toNat_ofNat']
    rw [Nat.mod_mod_of_dvd _ (by norm_num), ← h, _root_.ecc_25519.leNat_eq,
      show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [pow_mul]; norm_num, _root_.ecc_25519.leL_byte _ _ hi,
      getElem!_pos out.val i hi]

theorem val_toZ' (a : Ecc.Spec.Ed25519.F) : (Ecc25519.toZ a).val = a.val :=
  _root_.ecc_25519.val_toZ a

theorem toZ_add' (a b : Ecc.Spec.Ed25519.F) : Ecc25519.toZ (a + b) = Ecc25519.toZ a + Ecc25519.toZ b :=
  _root_.ecc_25519.toZ_add a b

theorem toZ_sub' (a b : Ecc.Spec.Ed25519.F) : Ecc25519.toZ (a - b) = Ecc25519.toZ a - Ecc25519.toZ b :=
  _root_.ecc_25519.toZ_sub a b

theorem toZ_one' : Ecc25519.toZ (1 : Ecc.Spec.Ed25519.F) = 1 := _root_.ecc_25519.toZ_one

theorem toZ_div' (a b : Ecc.Spec.Ed25519.F) :
    Ecc25519.toZ (Ecc.Spec.Fp.div a b) = Ecc25519.toZ a / Ecc25519.toZ b :=
  _root_.ecc_25519.toZ_div a b

theorem toZ_ofNat' (n : Nat) : Ecc25519.toZ (Ecc.Spec.Fp.ofNat n : Ecc.Spec.Ed25519.F) = (n : Ecc25519.F) :=
  _root_.ecc_25519.toZ_ofNat n

/-- `edwards_y` is RFC 7748's `y = (u - 1) / (u + 1)` (`edwardsY`). -/
theorem edwards_y_spec (u : Array Std.U8 32#usize) :
    onion.inner.edwards_y u ⦃ r => r.map (fun y => nats y.val) = edwardsY (nats u.val) ⦄ := by
  unfold onion.inner.edwards_y
  step with _root_.ecc_25519.fe_from_bytes_spec u as ⟨a, hab, har⟩
  have ha : Ecc25519.Elem a ((Ecc25519.leNat u % 2 ^ 255 : Nat) : Ecc25519.F) :=
    ⟨_root_.ecc_25519.bounded_carried hab, har⟩
  simp only [anon_rpc_tor.ecc_25519.field.radix51.FieldElement.ONE, bind_ok]
  step with _root_.ecc_25519.fe_add ha _root_.ecc_25519.one_elem as ⟨d, hd⟩
  step with _root_.ecc_25519.fe_is_zero hd as ⟨c, hc⟩
  step with _root_.ecc_25519.ch_to_bool_spec hc as ⟨b, hb⟩
  unfold edwardsY
  generalize hx : (Ecc.Spec.Fp.ofNat (Ecc.Spec.Ed25519.leInteger ((nats u.val).map UInt8.ofNat) % 2 ^ 255) :
    Ecc.Spec.Ed25519.F) = x
  have hX : Ecc25519.toZ x = ((Ecc25519.leNat u % 2 ^ 255 : Nat) : Ecc25519.F) := by
    rw [← hx, toZ_ofNat', leInteger_nats, ← _root_.ecc_25519.leNat_eq]
  have hz : (x + 1).val = 0 ↔ ((Ecc25519.leNat u % 2 ^ 255 : Nat) : Ecc25519.F) + 1 = 0 := by
    rw [← val_toZ', toZ_add', toZ_one', hX, ZMod.val_eq_zero]
  by_cases hb1 : b = true
  · have h0 := hb.mp hb1
    simp only [hb1, if_true, WP.spec_ok, Option.map_none, hz.mpr h0, if_true]
  · have h0 : ¬ (((Ecc25519.leNat u % 2 ^ 255 : Nat) : Ecc25519.F) + 1 = 0) := fun e => hb1 (hb.mpr e)
    simp only [hb1, Bool.false_eq_true, if_false]
    rw [if_neg (fun e => h0 (hz.mp e))]
    step with _root_.ecc_25519.fe_sub ha _root_.ecc_25519.one_elem as ⟨s1, hs1⟩
    step with _root_.ecc_25519.fe_invert hd as ⟨s2, hs2⟩
    step with _root_.ecc_25519.fe_mul hs1 hs2 as ⟨s3, hs3⟩
    step with _root_.ecc_25519.fe_to_bytes_spec hs3 as ⟨o, ho⟩
    simp only [WP.spec_ok, Option.map_some, Option.some.injEq]
    apply nats_leOctets
    have e := toZ_div' (x - 1) (x + 1)
    rw [toZ_sub', toZ_add', toZ_one', hX, div_eq_mul_inv] at e
    rw [ho, ← val_toZ']
    exact congrArg ZMod.val e.symm

end AnonRpcTor.Proofs.OnionInner
